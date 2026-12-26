#!/usr/bin/env bash
set -euo pipefail

mode="${1:---check}"
case "$mode" in
  --quick|--check|--paper) ;;
  *)
    echo "Usage: bash verify.sh [--quick|--check|--paper]" >&2
    exit 2
    ;;
esac

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

if [[ -x ".venv/bin/python" ]]; then
  PY=".venv/bin/python"
else
  PY="python3"
fi

echo "==> Checksums (before)"
sha256sum -c --quiet SHA256SUMS.txt

tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

echo "==> Quick checks (chains, summary, Lean 4.36.0)"
"$PY" -B src/families_chain.py --check
"$PY" -B src/report_ext.py --check
bash src/lean.sh "$tmp/lean"
cmp -s logs/axioms.txt "$tmp/lean/axioms.txt" || {
  echo "ERROR: logs/axioms.txt differs from fresh Lean build" >&2
  exit 1
}

if [[ "$mode" == "--check" || "$mode" == "--paper" ]]; then
  echo "==> Compiling plantri and C++17 OpenMP census"
  gcc -O3 -w src/plantri/plantri.c -o "$tmp/plantri"
  g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror src/census_ext.cpp -o "$tmp/census_ext"

  echo "==> Re-running exhaustive census (8 <= n <= 36)"
  : > "$tmp/tri_8_32.txt"
  for t in $(seq 6 18); do
    "$tmp/plantri" -ba "$t" >> "$tmp/tri_8_32.txt"
  done
  "$tmp/census_ext" --gaps "$tmp/gaps_8_32.txt" < "$tmp/tri_8_32.txt" > "$tmp/census_8_32.csv"
  cmp -s results/census_8_32.csv "$tmp/census_8_32.csv" || {
    echo "ERROR: census_8_32.csv mismatch" >&2
    exit 1
  }
  cmp -s results/gaps_8_32.txt "$tmp/gaps_8_32.txt" || {
    echo "ERROR: gaps_8_32.txt mismatch" >&2
    exit 1
  }

  "$tmp/plantri" -ba 19 | "$tmp/census_ext" --gaps "$tmp/gaps_34.txt" > "$tmp/census_34.csv"
  cmp -s results/census_34.csv "$tmp/census_34.csv" || {
    echo "ERROR: census_34.csv mismatch" >&2
    exit 1
  }
  cmp -s results/gaps_34.txt "$tmp/gaps_34.txt" || {
    echo "ERROR: gaps_34.txt mismatch" >&2
    exit 1
  }

  "$tmp/plantri" -ba 20 | "$tmp/census_ext" --gaps "$tmp/gaps_36.txt" > "$tmp/census_36.csv"
  cmp -s results/census_36.csv "$tmp/census_36.csv" || {
    echo "ERROR: census_36.csv mismatch" >&2
    exit 1
  }
  cmp -s results/gaps_36.txt "$tmp/gaps_36.txt" || {
    echo "ERROR: gaps_36.txt mismatch" >&2
    exit 1
  }

  echo "==> Checking splices, chunk468, and independent HiGHS/PySAT verifier"
  "$PY" -B src/splices.py --check
  "$PY" -B src/chunk468.py --check
  "$PY" -B src/independent_verify.py --check
fi

if [[ "$mode" == "--paper" ]]; then
  echo "==> Compiling LaTeX manuscript in temp dir"
  mkdir -p "$tmp/paper"
  cp paper/barnette_gap.tex paper/refs.bib "$tmp/paper/"
  (
    cd "$tmp/paper"
    tectonic -C --reruns 2 --keep-logs barnette_gap.tex
  )
  if grep -E 'Overfull|Underfull|Warning:|undefined|Missing character:' "$tmp/paper/barnette_gap.log"; then
    echo "ERROR: LaTeX log contains warnings/overfull/underfull/undefined entries" >&2
    exit 1
  fi
  pdftotext -layout paper/barnette_gap.pdf "$tmp/paper_orig.txt"
  pdftotext -layout "$tmp/paper/barnette_gap.pdf" "$tmp/paper_new.txt"
  cmp -s "$tmp/paper_orig.txt" "$tmp/paper_new.txt" || {
    echo "ERROR: pdftotext layout mismatch against paper/barnette_gap.pdf" >&2
    exit 1
  }
fi

echo "==> Checksums (after)"
sha256sum -c --quiet SHA256SUMS.txt
echo "PASS ($mode, hashes unchanged)"
