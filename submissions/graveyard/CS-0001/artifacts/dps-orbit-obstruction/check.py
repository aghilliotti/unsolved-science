#!/usr/bin/env python3
"""Recheck the rank-48 input and its 16 disjoint trace witnesses, offline."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
N = 4
RANK = 48
DIGESTS = {
    "L": "8eba3256d1012fe794b90c2a1fcead5ccc0db966cc388c2a51609845406b8617",
    "R": "4bc68b6dd3c8125aa59ebb7de706a54520876cfabcc83a4f5dc84ebfd60c1fe5",
    "P": "f67faa68030d6ac4e625e800800f60fe74722188b7189b86b34b34d8a4833f1d",
}
# Indices are one-based and follow the row (L, R) / column (P) order in PLinOpt.
PAIRS = (
    (1, 12), (2, 15), (3, 4), (5, 19), (6, 9), (7, 17), (8, 25), (10, 34),
    (11, 28), (13, 40), (14, 38), (16, 35), (21, 44), (22, 24), (26, 32),
    (27, 48),
)


def read_sms(source_dir, mode, rows, columns):
    path = source_dir / f"4x4x4_48_rational_{mode}.sms"
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != DIGESTS[mode]:
        raise ValueError(f"Unexpected source bytes for {path.name}")
    lines = [
        line.split() for line in raw.decode().splitlines()
        if line.strip() and not line.startswith("#")
    ]
    if lines[0] != [str(rows), str(columns), "R"] or lines[-1] != ["0", "0", "0"]:
        raise ValueError(f"Unexpected sparse matrix layout for {path.name}")
    matrix = [[Fraction(0) for _ in range(columns)] for _ in range(rows)]
    for row, column, value in lines[1:-1]:
        matrix[int(row) - 1][int(column) - 1] = Fraction(value)
    return matrix


def transpose(matrix):
    return [list(column) for column in zip(*matrix)]


def reshape(row):
    return [row[start:start + N] for start in range(0, len(row), N)]


def multiply(left, right):
    return [[sum(x * y for x, y in zip(row, column))
             for column in zip(*right)] for row in left]


def trace_product(left, right):
    return sum(left[i][j] * right[j][i] for i, j in product(range(N), repeat=2))


def verify_identity(left, right, output):
    """Check every coefficient of the bilinear identity by dense contraction."""
    for a, b, c, d, e, f in product(range(N), repeat=6):
        actual = sum(u[a*N+b] * v[c*N+d] * w[e*N+f]
                     for u, v, w in zip(left, right, output))
        expected = int(a == e and b == c and d == f)
        if actual != expected:
            raise ValueError(f"Tensor mismatch at {(a, b, c, d, e, f)}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="also check the pinned PLinOpt source matrices")
    parser.add_argument("--payload", type=Path, help="write U, V, W for the Unsolved verifier")
    args = parser.parse_args()
    if args.payload and args.source_dir is None:
        parser.error("--payload requires --source-dir")

    labels = [label for pair in PAIRS for label in pair]
    if len(set(labels)) != 32 or len(labels) != 32 or any(not 1 <= i <= RANK for i in labels):
        raise ValueError("Expected 16 disjoint pairs of published term labels")
    data = json.loads((ROOT / "trace-witnesses.json").read_text(encoding="utf-8"))
    loops = {int(label): reshape([Fraction(entry, 4) for entry in row])
             for label, row in data.items()}
    if set(loops) != set(labels) or any(len(row) != N * N for row in data.values()):
        raise ValueError("Expected one 4x4 matrix per term in the certificate")

    if args.source_dir is not None:
        left = read_sms(args.source_dir, "L", RANK, N * N)
        right = read_sms(args.source_dir, "R", RANK, N * N)
        output = transpose(read_sms(args.source_dir, "P", N * N, RANK))
        verify_identity(left, right, output)
        u, v, w = ([reshape(row) for row in matrix] for matrix in (left, right, output))
        for label, loop in loops.items():
            i = label - 1
            if multiply(multiply(u[i], v[i]), transpose(w[i])) != loop:
                raise ValueError(f"Certificate matrix for term {label} differs from source")
        print("Verified 4,096 tensor coefficients and source correspondence.")
        if args.payload:
            payload = dict(m=N, k=N, n=N, U=u, V=v, W=w)
            args.payload.write_text(json.dumps(payload, default=str) + "\n", encoding="utf-8")

    for i, j in PAIRS:
        value = trace_product(loops[i], loops[j])
        if value != Fraction(1, 2):
            raise ValueError(f"Pair {(i, j)}: expected 1/2, got {value}")
        print(f"({i:2d}, {j:2d}): {value}")
    print("Verified all 16 disjoint trace witnesses.")


if __name__ == "__main__":
    main()
