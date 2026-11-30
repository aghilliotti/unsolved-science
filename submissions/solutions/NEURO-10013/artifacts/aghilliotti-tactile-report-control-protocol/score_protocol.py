"""Score the locked tactile report protocol from eligible EEG trial features."""

import argparse
import csv
import json
import math
from collections import defaultdict
from fractions import Fraction

FIELDS = (
    "subject", "run", "trial", "sdt", "amp", "latency", "confidence",
    "late", "early", "pre",
)


def read_trials(path):
    with open(path, newline="", encoding="utf-8") as src:
        reader = csv.DictReader(src)
        if reader.fieldnames != list(FIELDS):
            raise ValueError("Unexpected CSV header. See Protocol.md.")
        rows = []
        seen = set()
        for raw in reader:
            row = dict(raw)
            row["trial"] = int(row["trial"])
            for field in FIELDS[4:]:
                row[field] = float(row[field])
            key = (row["subject"], row["run"], row["trial"])
            if key in seen or row["trial"] < 1 or not all(key[:2]):
                raise ValueError(f"Invalid or repeated trial {key}")
            seen.add(key)
            if (
                not all(math.isfinite(row[key]) for key in FIELDS[4:])
                or not 0.25 <= row["latency"] < 1.75
                or not 0 <= row["confidence"] <= 100
                or row["sdt"] not in {"hit", "miss", "cr", "fa"}
                or (row["sdt"] in {"cr", "fa"} and row["amp"] != 0)
            ):
                raise ValueError(f"Invalid data for trial {key}")
            rows.append(row)
    return rows


def pairs_by_subject(rows, positive_control):
    strata = defaultdict(lambda: ([], []))
    labels = ("hit", "cr") if positive_control else ("hit", "miss")
    for row in rows:
        if row["sdt"] not in labels or (positive_control and row["confidence"] < 75):
            continue
        key = (
            row["subject"], row["run"], (row["trial"] - 1) // 50,
            int(4 * (row["latency"] - 0.25)),
        )
        if not positive_control:
            key += (row["amp"],)
        strata[key][labels.index(row["sdt"])].append(row)
    pairs = defaultdict(list)
    for key, (left, right) in strata.items():
        pairs[key[0]].extend(zip(
            sorted(left, key=lambda row: row["trial"]),
            sorted(right, key=lambda row: row["trial"]),
        ))
    return pairs


def score(pairs, field):
    doubled_wins = sum(
        int(first[field] >= second[field]) + int(first[field] > second[field])
        for first, second in pairs
    )
    return Fraction(doubled_wins, 2 * len(pairs))


def sign_test(scores, threshold, side):
    n = len(scores)
    if side == "above":
        favorable = sum(value > threshold for value in scores)
    else:
        favorable = sum(value < threshold for value in scores)
    return Fraction(sum(math.comb(n, k) for k in range(favorable, n + 1)), 2**n)


def analyze(rows):
    main = pairs_by_subject(rows, positive_control=False)
    positive = pairs_by_subject(rows, positive_control=True)
    participants = sorted({row["subject"] for row in rows})
    scores = {}
    counts = {}
    for subject in participants:
        p, m = positive[subject], main[subject]
        counts[subject] = {"main": len(m), "positive": len(p)}
        if min(len(p), len(m)) >= 10:
            scores[subject] = {
                "main": score(m, "late"),
                "positive": score(p, "early"),
                "pre": score(m, "pre"),
            }
    report = {"counts": counts, "subjects": len(scores)}
    if len(scores) < 10:
        return report | {"status": "insufficient_support"}
    tests = {
        "main": ("main", Fraction("0.55"), "above"),
        "positive": ("positive", Fraction("0.55"), "above"),
        "pre_lower": ("pre", Fraction("0.40"), "above"),
        "pre_upper": ("pre", Fraction("0.60"), "below"),
    }
    p_values = {
        name: sign_test([record[field] for record in scores.values()], threshold, side)
        for name, (field, threshold, side) in tests.items()
    }
    passed = {name: p <= Fraction("0.05") for name, p in p_values.items()}
    if not all(passed[name] for name in ("positive", "pre_lower", "pre_upper")):
        status = "control_failed"
    elif passed["main"]:
        status = "report_association_supported"
    else:
        status = "association_not_established"
    return report | {
        "status": status,
        "scores": {
            subject: {name: float(value) for name, value in record.items()}
            for subject, record in scores.items()
        },
        "p_values": {name: float(value) for name, value in p_values.items()},
    }


def self_test():
    rows = []
    for subject in range(12):
        for pair_index in range(10):
            for offset, label in enumerate(("hit", "miss", "cr")):
                rows.append({
                    "subject": str(subject), "run": "1",
                    "trial": 3 * pair_index + offset + 1, "sdt": label,
                    "amp": 0 if label == "cr" else 0.05,
                    "latency": 1, "confidence": 80,
                    "late": int(label == "hit"), "early": int(label == "hit"),
                    "pre": 0,
                })
    assert analyze(rows)["status"] == "report_association_supported"
    assert analyze(rows[:270])["status"] == "insufficient_support"
    assert analyze([row | {"early": 0} for row in rows])["status"] == "control_failed"
    pre_signal = [row | {"pre": row["late"]} for row in rows]
    assert analyze(pre_signal)["status"] == "control_failed"
    late_null = [row | {"late": 0} for row in rows]
    assert analyze(late_null)["status"] == "association_not_established"
    print("PASS: primary, positive-control, negative-control and sample gates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="?")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        if not args.csv:
            parser.error("Provide a feature CSV or --self-test.")
        print(json.dumps(analyze(read_trials(args.csv)), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
