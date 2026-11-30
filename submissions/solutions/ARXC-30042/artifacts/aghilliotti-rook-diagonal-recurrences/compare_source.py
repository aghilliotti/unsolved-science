"""Compare verified recurrences with the authors' Mathematica or Maple files."""

import argparse
import ast
import hashlib
import json
from math import gcd
from pathlib import Path
import re

from sympy import Poly, Symbol

from verify import DEGREES

n = Symbol('n')


def evaluate(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return Poly(node.value, n, domain='ZZ')
    if isinstance(node, ast.Name) and node.id == 'n':
        return Poly(n, n, domain='ZZ')
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        operand = evaluate(node.operand)
        return -operand if isinstance(node.op, ast.USub) else operand
    if isinstance(node, ast.BinOp):
        left = evaluate(node.left)
        if isinstance(node.op, ast.Pow) and isinstance(node.right, ast.Constant) and type(node.right.value) is int and 0 <= node.right.value <= 1000:
            return left**node.right.value
        right = evaluate(node.right)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
    raise ValueError(ast.dump(node))


def normalize(rows):
    scalar = gcd(*(entry for row in rows for entry in row))
    if rows[-1][-1] < 0:
        scalar = -scalar
    return [[entry // scalar for entry in row] for row in rows]


def parse(d, expression):
    row = [None] * (d + 1)
    pieces = re.split(r'\*\s*f\[\s*(?:([1-9][0-9]*)\s*\+\s*)?n\s*\]', expression)
    assert len(pieces) == 2 * (d + 1) + 1 and not pieces[-1].strip(), d
    for coefficient, k in zip(pieces[0:-1:2], pieces[1:-1:2]):
        p = evaluate(ast.parse(coefficient.strip().replace('^', '**'), mode='eval').body)
        shift = int(k or 0)
        assert row[shift] is None
        row[shift] = list(map(int, p.all_coeffs()[::-1]))
    assert all(row)
    return normalize(row)


def compare(d, source, write):
    row = parse(d, source)
    path = Path(__file__).with_name(f'rook-{d}.json')
    if write:
        path.write_text(json.dumps(row) + '\n')
    else:
        assert row == json.loads(path.read_text()), d
        print(f'd={d} exact match against author coefficients, up to nonzero scalar')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('supplement', type=Path, help='Directory with Mathematica rooksD-rec.m files, or Maple ManuelRookRecurrences file')
    parser.add_argument('--write', action='store_true', help='Create the normalized JSON files from the author supplement')
    args = parser.parse_args()
    if args.supplement.is_dir():
        fingerprint_path = Path(__file__).with_name('source-sha256.txt')
        fingerprints = dict(reversed(line.split()) for line in fingerprint_path.read_text().splitlines())
        for d in DEGREES:
            path = args.supplement / f'rooks{d}-rec.m'
            source = path.read_bytes()
            assert hashlib.sha256(source).hexdigest() == fingerprints[path.name], path
            expression = re.sub(r'\(\*.*?\*\)', ' ', source.decode().replace(chr(92) + chr(10), ''), flags=re.DOTALL)
            compare(d, expression.replace('\n', ' '), args.write)
    else:
        source = args.supplement.read_text().replace('\\\n', '').replace('\n',' ')
        rows = dict(re.findall(r'RRope\[(\d+)\]:=([^:]+):', source))
        for d in range(4, 10):
            compare(d, rows[str(d)], args.write)
