"""Aggregate and verify the complete exhaustive Barnette census (8 <= n <= 36)."""
from collections import Counter
from pathlib import Path
import csv
import sys

ROOT = Path(__file__).resolve().parents[1]


def load_csv(path):
    with path.open() as f:
        return [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    rows_8_32 = load_csv(ROOT / "results" / "census_8_32.csv")
    rows_34 = load_csv(ROOT / "results" / "census_34.csv")
    rows_36 = load_csv(ROOT / "results" / "census_36.csv")
    all_rows = rows_8_32 + rows_34 + rows_36

    assert len(rows_8_32) == 2306
    assert len(rows_34) == 4583
    assert len(rows_36) == 15374
    assert len(all_rows) == 22263

    counts = Counter()
    totals = Counter()
    gap_list = []
    for r in all_rows:
        n = r["n"]
        assert r["cf"] >= r["nu"] >= r["fac"] >= 2 * r["a"] + r["b"]
        assert r["cf"] >= r["Cl"] + r["Fr"]
        is_468 = (r["dec"] == 0 and r["big"] == 0)
        is_46 = (r["oct"] == 0 and is_468)
        if is_46:
            assert r["cf"] == r["Cl"] + r["Fr"] == r["nu"]
        if r["cf"] > r["nu"]:
            gap_list.append((n, r["id"], r["fac"], r["nu"], r["cf"], is_468))
        flags = {
            "graphs": 1,
            "pm": r["pm"],
            "only46": int(is_46),
            "only468": int(is_468),
            "above_Cl_Fr": int(r["cf"] > r["Cl"] + r["Fr"]),
            "above_face": int(r["cf"] > r["fac"]),
            "above_pack": int(r["cf"] > r["nu"]),
            "above_pack_468": int(r["cf"] > r["nu"] and is_468),
        }
        for k, v in flags.items():
            counts[(n, k)] += v
            totals[k] += v

    keys = ["graphs", "pm", "only46", "only468", "above_Cl_Fr", "above_face", "above_pack", "above_pack_468"]
    lines = ["n," + ",".join(keys)]
    for n in range(8, 37, 2):
        lines.append(str(n) + "," + ",".join(str(counts[(n, k)]) for k in keys))
    lines.append("total," + ",".join(str(totals[k]) for k in keys))
    table = "\n".join(lines) + "\n"

    # Verify exact gap discoveries
    assert len(gap_list) == 8, gap_list
    assert [(x[0], x[1], x[2], x[3], x[4], x[5]) for x in gap_list] == [
        (32, 790, 18, 19, 20, True),
        (32, 1566, 18, 19, 20, False),
        (34, 2175, 20, 20, 21, False),
        (34, 3725, 20, 20, 21, False),
        (34, 3760, 20, 20, 21, True),
        (36, 35, 21, 22, 23, False),
        (36, 7034, 21, 22, 23, False),
        (36, 7327, 21, 22, 23, False),
    ], gap_list

    out_path = ROOT / "results" / "summary_8_36.csv"
    if mode == "--write":
        out_path.write_text(table)
    elif mode == "--check":
        assert out_path.read_text() == table, "summary_8_36.csv mismatch"
    else:
        raise SystemExit("usage: report_ext.py [--check|--write]")
    print(table, end="")


if __name__ == "__main__":
    main()
