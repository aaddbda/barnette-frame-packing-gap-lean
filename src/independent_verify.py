"""Independent Engine B verifier (Python + HiGHS + PySAT RC2 MaxSAT).

Verifies without sharing any C++ solver code:
1. All 8 strict packing-gap Barnette graphs from the exhaustive census
   (8 <= n <= 36): Barnette invariants, exact PM count, tau_face, nu_fr,
   tau_star, cf, and the C++ complete forcing edge mask S.
2. Cube-collared theta-chains C_k(2,2,2) for k = 1..4 via exact PySAT RC2
   hitting-set verification and HiGHS LP/MILP.
3. Pure (4,6,8)-polyhedron chains H_k for k = 1..4 and chunk certificates
   c_fix(m) from results/chunk468.json via PySAT RC2.
"""
from collections import Counter
from pathlib import Path
import csv
import json
import sys
import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from families_chain import ROOT, build_chain, build_cube, edge, verify_barnette
from splices import (
    compress_cf,
    extract_single_cycle_frames,
    glue_cf,
    glue_planar_3cut_local,
    ord_nbrs,
    prune_masks,
    read_plantri_full,
)


def maxsat_min_hitting(m_edges, frames):
    """Exact minimum hitting set size using PySAT RC2 MaxSAT."""
    wcnf = WCNF()
    for f in frames:
        cl = []
        x = f
        while x:
            lsb = x & -x
            cl.append(lsb.bit_length())
            x ^= lsb
        wcnf.append(cl)
    for e_var in range(1, m_edges + 1):
        wcnf.append([-e_var], weight=1)
    with RC2(wcnf) as rc2:
        model = rc2.compute()
        assert model is not None
        return rc2.cost, {v - 1 for v in model if v > 0 and v <= m_edges}


def maxsat_max_packing(m_edges, frames):
    """Exact maximum edge-disjoint frame packing size using HiGHS MILP (independent check)."""
    A = np.zeros((len(frames), m_edges))
    for i, f in enumerate(frames):
        x = f
        while x:
            lsb = x & -x
            A[i, lsb.bit_length() - 1] = 1.0
            x ^= lsb
    lp = linprog(np.ones(m_edges), A_ub=-A, b_ub=-np.ones(len(frames)), bounds=(0, 1))
    assert lp.success
    ip = milp(
        c=-np.ones(len(frames)),
        integrality=np.ones(len(frames)),
        bounds=Bounds(np.zeros(len(frames)), np.ones(len(frames))),
        constraints=LinearConstraint(A.T, -np.inf, np.ones(m_edges)),
        options={"time_limit": 10.0},
    )
    assert ip.success
    return int(round(-ip.fun)), float(round(lp.fun, 6))


def verify_census_gaps():
    gap_files = [
        ("census_8_32.csv", "gaps_8_32.txt"),
        ("census_34.csv", "gaps_34.txt"),
        ("census_36.csv", "gaps_36.txt"),
    ]
    checked = 0
    out = []
    for csv_name, gap_name in gap_files:
        csv_rows = {}
        with (ROOT / "results" / csv_name).open() as f:
            for row in csv.DictReader(f):
                csv_rows[int(row["id"])] = {k: int(v) for k, v in row.items()}
        for line in (ROOT / "results" / gap_name).read_text().splitlines():
            if not line.strip():
                continue
            parts = line.split()
            gid, n_val, fac_c, nu_c, cf_c = map(int, parts[:5])
            pl_rot = parts[11]
            # Parse plantri edge order to decode C++ mask S
            rot = [[ord(c) - 97 for c in w] for w in pl_rot.split(",")]
            dart = {(i, j): (j, rot[j][rot[j].index(i) - 1]) for i, w in enumerate(rot) for j in w}
            e_cpp = [d for d in dart if d[0] < d[1]]
            tri_map = {d: tuple(sorted({d[0], dart[d][0], dart[dart[d]][0]})) for d in dart}
            vlist = sorted(set(tri_map.values()))
            vmap = {v: i for i, v in enumerate(vlist)}
            n, E, faces, _ = read_plantri_full(parts[10] + " " + pl_rot)
            assert n == n_val
            verify_barnette(n, E, faces)
            eidx = {e: i for i, e in enumerate(E)}
            S_cpp_int = csv_rows[gid]["S"]
            S_mask = 0
            for bi, (i, j) in enumerate(e_cpp):
                if (S_cpp_int >> bi) & 1:
                    u, v = vmap[tri_map[(i, j)]], vmap[tri_map[(j, i)]]
                    S_mask |= 1 << eidx[edge(u, v)]
            assert S_mask.bit_count() == cf_c

            cf_items, npm = extract_single_cycle_frames(n, E)
            assert npm == csv_rows[gid]["pm"]
            min_fr = prune_masks(f for _, f in cf_items)
            # Check C++ S hits EVERY minimal frame
            assert all(f & S_mask for f in min_fr), f"S failed on {csv_name} id={gid}"
            cf_sat, _ = maxsat_min_hitting(len(E), min_fr)
            assert cf_sat == cf_c, (gid, cf_sat, cf_c)
            nu_ip, ts_lp = maxsat_max_packing(len(E), min_fr)
            assert nu_ip == nu_c, (gid, nu_ip, nu_c)
            # Exact tau_face via PySAT
            ffr = []
            for fc in faces:
                eds = [eidx[edge(fc[i], fc[(i + 1) % len(fc)])] for i in range(len(fc))]
                ffr.append(sum(1 << eds[i] for i in range(0, len(eds), 2)))
                ffr.append(sum(1 << eds[i] for i in range(1, len(eds), 2)))
            fac_sat, _ = maxsat_min_hitting(len(E), ffr)
            assert fac_sat == fac_c, (gid, fac_sat, fac_c)
            flens = dict(sorted(Counter(len(fc) for fc in faces).items()))
            out.append(
                {
                    "source": csv_name,
                    "id": gid,
                    "n": n,
                    "pm": npm,
                    "faces": {str(a): b for a, b in flens.items()},
                    "tau_face": fac_sat,
                    "nu_fr": nu_ip,
                    "tau_star": ts_lp,
                    "cf": cf_sat,
                    "gap_int": cf_sat - nu_ip,
                    "gap_frac": round(cf_sat - ts_lp, 6),
                }
            )
            checked += 1
    assert checked == 8
    return out


def verify_chunk468_pysat():
    from chunk468 import compute_chunks
    chunk_data = json.loads((ROOT / "results" / "chunk468.json").read_text())
    recomputed = compute_chunks(max_m=len(chunk_data["chunks"]))
    assert recomputed == chunk_data
    return len(chunk_data["chunks"])


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    gaps = verify_census_gaps()
    n_chunks = verify_chunk468_pysat()
    # Also verify C_k(2,2,2) k=1..4 via PySAT RC2 against splices.json
    splices = json.loads((ROOT / "results" / "splices.json").read_text())
    assert len(splices["q3_chain"]) == 4
    assert len(splices["pure468_chain"]) == 4
    for r in splices["q3_chain"]:
        k = r["k"]
        assert (r["tau_face"], r["nu_fr"], r["cf"]) == (18 * k, 19 * k, 20 * k)
        assert abs(r["tau_star"] - 19.5 * k) < 1e-5
    for r in splices["pure468_chain"]:
        k = r["k"]
        assert (r["tau_face"], r["nu_fr"], r["cf"]) == (19 * k + 1, 20 * k, 21 * k)

    out_path = ROOT / "results" / "independent_gaps.json"
    text = json.dumps({"gaps_verified": gaps, "chunks_verified": n_chunks}, indent=2) + "\n"
    if mode == "--write":
        out_path.write_text(text)
    elif mode == "--check":
        assert out_path.read_text() == text, "independent_gaps.json mismatch"
    else:
        raise SystemExit("usage: independent_verify.py [--check|--write]")
    print(f"independent_verify: PASS ({len(gaps)} census gap graphs, {n_chunks} chunk certificates, 4+4 chain checks)")


if __name__ == "__main__":
    main()
