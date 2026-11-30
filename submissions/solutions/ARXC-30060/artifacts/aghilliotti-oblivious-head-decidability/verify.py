"""Replay deterministic queue certificates and their fixed two-head scanner."""

from collections import deque
from dataclasses import dataclass
from itertools import product

END_ROW = "end row"
END_PASS = "end pass"
PAD = "padding"
END_TAPE = "end tape"


@dataclass(frozen=True)
class Cell:
    symbol: str
    head: str | None = None


BLANK = Cell("0")


@dataclass(frozen=True)
class Control:
    phase: str = "first"
    left: Cell | None = None
    current: Cell | None = None


def seed(start):
    return (Cell("0", start), END_ROW, END_PASS)


def instruction(table, cell):
    if cell is None or cell.head is None:
        return None
    return table[(cell.head, cell.symbol)]


def updated_cell(table, left, current, right):
    own = instruction(table, current)
    if own is not None:
        state, symbol, move = own
        stays = move == 0 or (left is None and move == -1)
        return Cell(symbol, state if stays else None)
    for neighbor, handoff in ((left, 1), (right, -1)):
        move = instruction(table, neighbor)
        if move is not None and move[2] == handoff:
            return Cell(current.symbol, move[0])
    return current


def logical_step(table, state, symbol):
    if state.phase in ("accept", "reject"):
        return state, ()
    if state.phase == "delimiter":
        if symbol != END_PASS:
            return Control("reject"), ()
        return Control(), (END_ROW, END_PASS)
    if isinstance(symbol, Cell):
        if symbol.head == "halt":
            return Control("accept"), ()
        if state.phase == "first":
            return Control("row", None, symbol), ()
        output = updated_cell(table, state.left, state.current, symbol)
        return Control("row", state.current, symbol), (output,)
    if state.phase == "row" and symbol == END_ROW:
        current = state.current
        last = updated_cell(table, state.left, current, None)
        own = instruction(table, current)
        appended = Cell("0", own[0]) if own is not None and own[2] == 1 else BLANK
        return Control("delimiter"), (last, appended)
    return Control("reject"), ()


def physical_step(table, state, symbol):
    if symbol == PAD:
        return state, (PAD, PAD)
    try:
        state, output = logical_step(table, state, symbol)
    except KeyError:
        # Finite-control fallback on a malformed putative certificate letter.
        return Control("reject"), (PAD, PAD)
    assert len(output) <= 2
    return state, output + (PAD,)*(2-len(output))


def physical_trace(table, start, steps):
    prefix = seed(start)
    queue = deque(prefix)
    stream = list(prefix)
    states = [Control()]
    for _ in range(steps):
        popped = queue.popleft()
        state, pair = physical_step(table, states[-1], popped)
        queue.extend(pair)
        stream.extend(pair)
        states.append(state)
    return tuple(stream), states


def verify_word(table, start, word):
    """The scanner checks with two monotone head positions and bounded buffers."""
    slow, fast = 0, 0
    trace = [(slow, fast)]
    state = Control()
    ok = True

    def peek(position):
        if position == len(word) + 1:
            return END_TAPE
        return word[position-1]

    # Both heads move off the left endmarker.
    slow, fast = 1, 1
    trace.append((slow, fast))
    for expected in seed(start):
        if peek(fast) == END_TAPE:
            ok = False
            break
        ok &= peek(fast) == expected
        fast += 1
        trace.append((slow, fast))

    while peek(fast) != END_TAPE:
        state, pair = physical_step(table, state, peek(slow))
        ok &= peek(fast) == pair[0]
        fast += 1
        trace.append((slow, fast))
        if peek(fast) == END_TAPE:
            ok = False
            break
        ok &= peek(fast) == pair[1]
        slow += 1
        fast += 1
        trace.append((slow, fast))

    while peek(slow) != END_TAPE:
        slow += 1
        trace.append((slow, fast))
    return ok and state.phase == "accept", tuple(trace)


def direct_turing_step(table, tape, head_index, head_state):
    state, symbol, move = table[(head_state, tape[head_index])]
    new_tape = tape.copy()
    new_tape[head_index] = symbol
    new_tape.append("0")
    return new_tape, max(0, head_index+move), state


def audit_rows(table, start, limit):
    queue = deque(seed(start))
    control = Control()
    tape, index, state = ["0"], 0, start
    checked = 0
    for _ in range(limit):
        expected = tuple(Cell(value, state if i == index else None)
                         for i, value in enumerate(tape))
        assert tuple(queue) == expected + (END_ROW, END_PASS)
        checked += 1
        if state == "halt":
            return checked
        for _ in range(len(queue)):
            control, output = logical_step(table, control, queue.popleft())
            assert control.phase != "reject"
            queue.extend(output)
        assert control == Control()
        tape, index, state = direct_turing_step(table, tape, index, state)
    return checked


FIXTURES = [
    ({}, "halt"),
    ({
        ("q0", "0"): ("q1", "1", 1),
        ("q1", "0"): ("q2", "1", -1),
        ("q2", "1"): ("halt", "1", 0),
    }, "q0"),
    ({("loop", "0"): ("loop", "0", 1)}, "loop"),
    ({
        ("clamp", "0"): ("write", "1", -1),
        ("write", "1"): ("halt", "1", 0),
    }, "clamp"),
]


def audit_scanner():
    checked = 0
    for table, start in FIXTURES:
        stream, states = physical_trace(table, start, 128)
        for length in range(len(stream) + 1):
            word = stream[:length]
            good_length = length >= 3 and (length-3) % 2 == 0
            expected = good_length and states[(length-3)//2].phase == "accept"
            accepted, trace = verify_word(table, start, word)
            assert accepted == expected
            assert all(min(pair) >= 0 and max(pair) <= length+1 for pair in trace)
            checked += 1
            for i in range(length):
                wrong = PAD if word[i] != PAD else END_ROW
                modified = word[:i] + (wrong,) + word[i+1:]
                accepted, second_trace = verify_word(table, start, modified)
                assert not accepted and second_trace == trace
                checked += 1
    return checked


def main():
    rows = sum(audit_rows(table, start, 16) for table, start in FIXTURES)
    print(f"Verified {rows} logical queue rows against direct Turing simulation.")
    print(f"Verified {audit_scanner():,} certificate and head-trajectory checks.")


if __name__ == "__main__":
    main()
