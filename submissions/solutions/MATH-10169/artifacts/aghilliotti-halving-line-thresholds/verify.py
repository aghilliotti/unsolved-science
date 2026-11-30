"""Verify all three integer witnesses using independent exact algorithms."""

from pathlib import Path
from crossings_verify import crossings
from dual_verify import count_halving
from exact import counts, side_masks


EXPECTED = {
    "n72_H221.txt": (72, 221, 382455),
    "n84_H271.txt": (84, 271, 717528),
    "n96_H320.txt": (96, 320, 1240748),
}


def main():
    base = Path(__file__).resolve().parent
    for name, expected in EXPECTED.items():
        points = [tuple(map(int, line.split())) for line in (base / name).read_text().splitlines()]
        n = len(points)
        direct = (n, *counts(side_masks(points), n))
        independent = (n, count_halving(points), crossings(points))
        if direct != expected or independent != expected:
            raise SystemExit(f"{name}: {direct=} {independent=} {expected=}")
        print(f"{name}: {n} points, {direct[1]} halving lines, {direct[2]} crossing pairs")


if __name__ == "__main__":
    main()
