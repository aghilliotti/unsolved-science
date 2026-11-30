"""Compare the multipartite formula with exhaustive quorum-color partitions."""


def integer_parts(total, minimum=1):
    if total == 0:
        yield ()
    for first in range(minimum, total + 1):
        for rest in integer_parts(total - first, first):
            yield (first,) + rest


def set_partitions(order):
    blocks = []

    def visit(vertex):
        if vertex == order:
            yield tuple(blocks)
            return
        bit = 1 << vertex
        for block in range(len(blocks)):
            blocks[block] ^= bit
            yield from visit(vertex + 1)
            blocks[block] ^= bit
        blocks.append(bit)
        yield from visit(vertex + 1)
        blocks.pop()

    return list(visit(0))


def closed_neighborhoods(parts):
    all_vertices = (1 << sum(parts)) - 1
    offset = 0
    result = []
    for size in parts:
        part = ((1 << size) - 1) << offset
        for vertex in range(offset, offset + size):
            closed = (all_vertices ^ part) | (1 << vertex)
            result.append((closed, closed.bit_count()))
        offset += size
    return result


def valid_coloring(blocks, closed):
    for block in blocks:
        remaining = block
        while remaining:
            next_bit = remaining & -remaining
            vertex = next_bit.bit_length() - 1
            neighbors, size = closed[vertex]
            if 2 * (block & neighbors).bit_count() < size:
                return False
            remaining ^= next_bit
    return True


def exhaustive(parts, partitions):
    closed = closed_neighborhoods(parts)
    best = 1
    for blocks in partitions:
        if len(blocks) > best and valid_coloring(blocks, closed):
            best = len(blocks)
    return best


def formula(parts):
    order = sum(parts)
    if len(parts) == 1:
        return order
    if max(parts) == order - 1:
        return 1 + order // 2
    if parts == (3, 3):
        return 3
    if order % 2 and sum(size % 2 for size in parts) >= 3:
        return 1
    return 2


def main():
    shapes = 0
    for order in range(1, 10):
        partitions = set_partitions(order)
        for parts in integer_parts(order):
            expected, actual = formula(parts), exhaustive(parts, partitions)
            assert expected == actual, (parts, expected, actual)
            shapes += 1
    assert shapes == 96
    print('All 96 complete multipartite shapes through order nine agree with exhaustive set-partition enumeration.')
    for parts in [(1,), (2,), (1, 1), (1, 6), (3, 3), (1, 1, 1), (1, 1, 1, 3), (1, 3, 5)]:
        print(parts, formula(parts))


if __name__ == '__main__':
    main()
