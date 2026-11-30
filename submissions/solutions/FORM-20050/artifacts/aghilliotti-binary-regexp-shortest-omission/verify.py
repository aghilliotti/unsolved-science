#!/usr/bin/env python3
"""Build standard regex trees and independently check their shortest excluded words."""
from collections import deque
import argparse

EPS = ("eps",)
ZERO = ("literal", "0")
ONE = ("literal", "1")


def either(*terms):
    return ("union", *terms)


def sequence(*terms):
    return ("concat", *terms)


def star(term):
    return ("star", term)


def copies(term, count):
    return sequence(*(term for _ in range(count)))


def expression(k):
    if k < 1:
        raise ValueError("counter requires at least one bit")
    token = either(ZERO, sequence(ONE, either(ZERO, ONE)))
    tail = star(token)
    low = ZERO
    high = sequence(ONE, ZERO)
    separator = sequence(ONE, ONE)
    data = sequence(either(EPS, ONE), ZERO)
    data_star = star(data)
    carry = star(high)
    gap = copies(token, k)

    wrong_next = []
    for expected, wrong in ((low, high), (high, low)):
        carry_input = sequence(carry, wrong)
        no_carry_input = sequence(data_star, low, data_star, expected)
        wrong_next.append(sequence(either(carry_input, no_carry_input), gap, wrong))

    short_block = sequence(copies(either(EPS, data), k - 1), separator)
    long_block = copies(data, k + 1)
    internal = sequence(separator, either(short_block, long_block, *wrong_next))
    bad_start = either(data, sequence(separator, star(low), high))
    bad_end = either(data, sequence(low, star(high), separator))
    return either(EPS, separator, sequence(tail, ONE),
                  sequence(bad_start, tail), sequence(tail, bad_end),
                  sequence(tail, internal, tail))


def width(tree):
    operation, *terms = tree
    if operation == "literal":
        return 1
    return sum(width(term) for term in terms)


class Thompson:
    def __init__(self, tree):
        self.arcs = []
        self.start, self.end = self.compile(tree)
        self.closure = [self.epsilon_closure(i) for i in range(len(self.arcs))]
        self.moves = {
            symbol: tuple(self.epsilon_move(v, symbol) for v in range(len(self.arcs)))
            for symbol in "01"
        }

    def vertex(self):
        v = len(self.arcs)
        self.arcs.append([])
        return v

    def add(self, a, b, symbol=None):
        self.arcs[a].append((symbol, b))

    def compile(self, node):
        operation, *terms = node
        start = self.vertex()
        end = self.vertex()
        if operation == "literal":
            self.add(start, end, terms[0])
        elif operation == "eps":
            self.add(start, end)
        elif operation == "star":
            first, last = self.compile(terms[0])
            self.add(start, end)
            self.add(start, first)
            self.add(last, first)
            self.add(last, end)
        elif operation == "union":
            for term in terms:
                first, last = self.compile(term)
                self.add(start, first)
                self.add(last, end)
        else:
            assert operation == "concat"
            previous = start
            for term in terms:
                first, last = self.compile(term)
                self.add(previous, first)
                previous = last
            self.add(previous, end)
        return start, end

    def epsilon_closure(self, v):
        reached = {v}
        pending = [v]
        while pending:
            current = pending.pop()
            for label, target in self.arcs[current]:
                if label is None and target not in reached:
                    reached.add(target)
                    pending.append(target)
        return frozenset(reached)

    def epsilon_move(self, v, symbol):
        return frozenset(u for label, w in self.arcs[v] if label == symbol
                         for u in self.closure[w])

    def successor(self, active, symbol):
        step = self.moves[symbol]
        return frozenset(u for v in active for u in step[v])

    def accepts(self, word):
        current = self.closure[self.start]
        for symbol in word:
            current = self.successor(current, symbol)
        return self.end in current

    def shortest_excluded(self):
        start = self.closure[self.start]
        pending = deque([start])
        previous = {start: (None, "")}
        while pending:
            active = pending.popleft()
            if self.end not in active:
                reverse_word = []
                while previous[active][0] is not None:
                    active, symbol = previous[active]
                    reverse_word.append(symbol)
                return "".join(reversed(reverse_word)), len(previous)
            for symbol in "01":
                nxt = self.successor(active, symbol)
                if nxt not in previous:
                    previous[nxt] = (active, symbol)
                    pending.append(nxt)
        return None, len(previous)


def counter_word(k):
    result = ["11"]
    for value in range(1 << k):
        result.extend("10" if value & (1 << bit) else "0" for bit in range(k))
        result.append("11")
    return "".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=8)
    args = parser.parse_args()
    for k in range(1, args.through + 1):
        tree = expression(k)
        assert width(tree) == 12 * k + 64
        machine = Thompson(tree)
        expected = counter_word(k)
        assert not machine.accepts(expected)
        forbidden, visited = machine.shortest_excluded()
        assert forbidden == expected
        assert len(forbidden) == (3 * k + 4) * (1 << (k - 1)) + 2
        print(f"k={k}: width {width(tree)}, shortest excluded length {len(forbidden)}, "
              f"{visited} subset states discovered")


if __name__ == "__main__":
    main()
