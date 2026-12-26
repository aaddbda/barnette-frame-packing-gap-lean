# Reproduction Guide — Track 8

All commands assume the current working directory is the root of this bundle (`track8_barnette_gap/`). No external network access is required during verification once the local toolchain and Python environment are installed.

## Prerequisites

- **C / C++:** `gcc` and `g++` with C++17 and OpenMP (`-fopenmp`), used to build `src/plantri/plantri.c` and `src/census_ext.cpp`.
- **Python:** Python 3.10+ with `numpy`, `scipy` (HiGHS LP/MILP backend), and `python-sat` (`RC2` MaxSAT). To keep verification isolated from system Python, install into a local `.venv/`:
  ```bash
  uv venv .venv
  uv pip install --python .venv/bin/python numpy scipy python-sat
  ```
  (Alternatively use `python3 -m venv .venv && .venv/bin/pip install numpy scipy python-sat`.)
- **Lean 4:** Lean `4.36.0` (exact version recorded in `lean/lean-toolchain`; zero Mathlib dependency, standard library only). Ensure `lean` is on `PATH`.
- **LaTeX & PDF checks (`--paper` mode only):** `tectonic`, `pdftotext` (poppler-utils), and `sha256sum` (coreutils).

## Verification Modes

The top-level driver `verify.sh` is **strictly non-mutating**: it compiles and writes all intermediate artifacts inside a fresh `mktemp -d` directory removed on exit, and checks `sha256sum -c --quiet SHA256SUMS.txt` both before and after running.

```bash
# Fast check (~15-30 s): checksums, chain/report consistency, full Lean 4.36.0 build & axiom audit
bash verify.sh --quick

# Full computational check (~2-3 min): adds plantri + C++17 OpenMP census (8 <= n <= 36),
# splice barrier checks, pure (4,6,8) chunk certificates, and independent HiGHS/PySAT verification
bash verify.sh --check

# Complete check incl. paper: adds clean tectonic compilation (zero warnings/overfull/underfull)
# and pdftotext -layout equality against paper/barnette_gap.pdf
bash verify.sh --paper
```

## Individual Scripts (Read-Only `--check` Mode)

If you want to run a specific stage individually:

- `.venv/bin/python -B src/families_chain.py --check` — checks `results/chains.json` (8 cube-collared theta-chain instances, Barnette topology + invariants).
- `.venv/bin/python -B src/report_ext.py --check` — verifies `results/summary_8_36.csv` against `results/census_*.csv`.
- `.venv/bin/python -B src/splices.py --check` — verifies `results/splices.json` (direct 3-edge-cut, $C_4$-expansion, pure $(4,8)$ 4-edge-cut, $H_1 \dots H_4$, and $G_{3760}$ zero-port witnesses).
- `.venv/bin/python -B src/chunk468.py --check` — verifies `results/chunk468.json` (dual HiGHS MILP + PySAT `RC2` fixed-bridge unit bounds for $m = 1 \dots 6$).
- `.venv/bin/python -B src/independent_verify.py --check` — cross-checks all 8 census gap graphs and all 6 chunk certificates independently.
- `bash src/lean.sh /tmp/lean_check` — builds all 17 Lean `4.36.0` modules with zero warnings, enforces forbidden-token and `theorem`-regex hygiene, runs `Audit.lean`, and checks every theorem's axioms are strictly inside `{propext, Classical.choice, Quot.sound}`.

Passing `--write` instead of `--check` regenerates a result file in place (which would require regenerating `SHA256SUMS.txt`).
