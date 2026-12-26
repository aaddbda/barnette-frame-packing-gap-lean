"""Exact fixed-bridge unit-certificate verifier for pure (4,6,8)-polyhedron chains.

Builds the shifted single-block ordered-difference hypergraph of
U_m = C_{6,L} + H_m + C_{6,R} (where H = G_{3760} from n=34 with opposite-color
(6,6,6) ports v0=28, v1=9). Asserts all 9 (p, q) port combinations exist on H so
every shifted row is a valid ordered difference of the full graph B_hat^{(m)}_t
with all outer bridges held fixed. Solves exact minimum hitting number c_fix(m)
via both HiGHS MILP and PySAT RC2 MaxSAT for m = 1..6.
"""
from collections import Counter
from pathlib import Path
import json
import sys
import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from scipy.optimize import Bounds, LinearConstraint, milp

from families_chain import ROOT, build_cube, edge, verify_barnette
from splices import glue_planar_3cut_local, ord_nbrs, prune_masks, read_plantri_full

ALL6 = [(a, b) for a in range(3) for b in range(3) if a != b]
# Unmirrored planar collar alignment between ord_nbrs(fH, v1) and ord_nbrs(fH, v0)
# realized by rotating Q_3 by shiftB=1 on each G_3760 -> Q_3 attachment.
PLANAR_PERM = (0, 2, 1)


def fill_diff(q1, p1, q2, p2, off):
    p1, p2 = PLANAR_PERM[p1], PLANAR_PERM[p2]
    res = 0
    for idx, (u, v) in enumerate(ALL6):
        l = 3 - u - v
        mv = (1 - int(q1 == u)) * (1 - int(p1 == v)) * (int(q1 == l) + int(p1 == l) - int(q1 == l and p1 == l))
        nv = (1 - int(q2 == u)) * (1 - int(p2 == v)) * (int(q2 == l) + int(p2 == l) - int(q2 == l and p2 == l))
        if mv and not nv:
            res |= 1 << (off + idx)
    return res


def compute_chunks(max_m=6):
    line3760 = next(l for l in (ROOT / "results" / "gaps_34.txt").read_text().splitlines() if l.startswith("3760 "))
    p3760 = line3760.split()
    nH, EH, fH, vfH = read_plantri_full(p3760[10] + " " + p3760[11])
    adjH, _ = verify_barnette(nH, EH, fH)
    colH = [-1] * nH
    colH[0] = 0
    q = [0]
    for u in q:
        for v in adjH[u]:
            if colH[v] == -1:
                colH[v] = 1 - colH[u]
                q.append(v)

    v0, v1 = 28, 9
    assert colH[v0] != colH[v1]
    assert vfH[v0] == (6, 6, 6) and vfH[v1] == (6, 6, 6)
    eidxH = {e: i for i, e in enumerate(EH)}
    eP = [eidxH[edge(v0, x)] for x in ord_nbrs(fH, v0)]
    eQ = [eidxH[edge(v1, x)] for x in ord_nbrs(fH, v1)]
    assert not (set(eP) & set(eQ))

    # Explicitly construct planar B_hat^(1)_2 and confirm the exact C_6 collar matrix = PLANAR_PERM.
    nQ, EQ, fQ = build_cube()
    nb, Eb, fb, _, mH1b = glue_planar_3cut_local(nQ, EQ, fQ, 7, nH, EH, fH, v0, shiftB=0)
    nb, Eb, fb, mA1, mQR1 = glue_planar_3cut_local(nb, Eb, fb, mH1b[v1], nQ, EQ, fQ, 0, shiftB=1)
    nb, Eb, fb, mA2, mQL2 = glue_planar_3cut_local(nb, Eb, fb, mQR1[7], nQ, EQ, fQ, 0, shiftB=0)
    nb, Eb, fb, mA3, mH2b = glue_planar_3cut_local(nb, Eb, fb, mQL2[7], nH, EH, fH, v0, shiftB=0)
    nb, Eb, fb, mA4, _ = glue_planar_3cut_local(nb, Eb, fb, mH2b[v1], nQ, EQ, fQ, 0, shiftB=1)
    verify_barnette(nb, Eb, fb)
    assert nb == 90 and len(Eb) == 135
    assert dict(sorted(Counter(len(fc) for fc in fb).items())) == {4: 22, 6: 9, 8: 16}
    # Check collar matrix between H1 (v1) and H2 (v0) on unmirrored H1 -> Q3(shift=1) -> H2
    nh2, Eh2, fh2, mA_c, mQ_c = glue_planar_3cut_local(nH, EH, fH, v1, nQ, EQ, fQ, 0, shiftB=1)
    nh2, Eh2, fh2, mB_c, mH2_c = glue_planar_3cut_local(nh2, Eh2, fh2, mQ_c[7], nH, EH, fH, v0, shiftB=0)
    verify_barnette(nh2, Eh2, fh2)
    adj_c = {u: set() for u in range(nh2)}
    for u, v in Eh2:
        adj_c[u].add(v)
        adj_c[v].add(u)
    qv_c = {mB_c[mQ_c[u]] for u in range(1, 7)}
    beta_c = [next(w for w in adj_c[mB_c[mA_c[x]]] if w in qv_c) for x in ord_nbrs(fH, v1)]
    alpha_c = [next(w for w in adj_c[mH2_c[x]] if w in qv_c) for x in ord_nbrs(fH, v0)]
    mat_c = [[int(alpha_c[j] in adj_c[beta_c[i]]) for j in range(3)] for i in range(3)]
    expected_mat = [[int(j != PLANAR_PERM[i]) for j in range(3)] for i in range(3)]
    assert mat_c == expected_mat, (mat_c, expected_mat)

    adj_e = [[] for _ in range(nH)]
    for ei, (u, v) in enumerate(EH):
        adj_e[u].append((v, ei))
        adj_e[v].append((u, ei))
    pms = []

    def enum(mask, cur):
        if not mask:
            pms.append(cur)
            return
        u = (mask & -mask).bit_length() - 1
        for v, ei in adj_e[u]:
            if (mask >> v) & 1:
                enum(mask ^ (1 << u) ^ (1 << v), cur | (1 << ei))

    enum((1 << nH) - 1, 0)
    assert len(pms) == 1200

    def pidx(m):
        return next(i for i, e in enumerate(eP) if (m >> e) & 1)

    def qidx(m):
        return next(i for i, e in enumerate(eQ) if (m >> e) & 1)

    # Assert ALL 9 (p, q) port combinations exist on H!
    pq_counts = {}
    for m in pms:
        key = (pidx(m), qidx(m))
        pq_counts[key] = pq_counts.get(key, 0) + 1
    assert len(pq_counts) == 9, f"Missing (p,q) port pairs: {pq_counts}"

    # Pre-prune H transitions by (pi, qi, pj, qj)
    trH = {}
    for M in pms:
        pi, qi = pidx(M), qidx(M)
        for N in pms:
            if M == N:
                continue
            pj, qj = pidx(N), qidx(N)
            d = int(M & ~N)
            if d.bit_count() <= 10:
                trH.setdefault((pi, qi, pj, qj), []).append(d)
    trH = {k: prune_masks(v) for k, v in trH.items()}

    # Build valid single-block ordered differences on U_1 (63 edges: 0..5 = C6_L, 6..56 = H, 57..62 = C6_R)
    base_fr = set()
    for (pi, qi, pj, qj), dlist in trH.items():
        for qp in range(3):
            dL = fill_diff(qp, pi, qp, pj, 0) if pi != pj else 0
            for pn in range(3):
                dR = fill_diff(qi, pn, qj, pn, 57) if qi != qj else 0
                for dH in dlist:
                    base_fr.add((dH << 6) | dL | dR)
    base_min = prune_masks(base_fr)

    chunks = []
    for m_blk in range(1, max_m + 1):
        m_edges = 57 * m_blk + 6
        frames = [f << (57 * r) for r in range(m_blk) for f in base_min]
        # Engine 1: HiGHS MILP
        A = np.zeros((len(frames), m_edges))
        for i, f in enumerate(frames):
            x = f
            while x:
                lsb = x & -x
                A[i, lsb.bit_length() - 1] = 1.0
                x ^= lsb
        ip = milp(
            c=np.ones(m_edges),
            integrality=np.ones(m_edges),
            bounds=Bounds(np.zeros(m_edges), np.ones(m_edges)),
            constraints=LinearConstraint(A, np.ones(len(frames)), np.inf),
        )
        assert ip.success
        c_milp = int(round(ip.fun))
        # Engine 2: PySAT RC2 MaxSAT (cross-check!)
        wcnf = WCNF()
        for f in frames:
            cl = []
            x = f
            while x:
                lsb = x & -x
                cl.append(lsb.bit_length())
                x ^= lsb
            wcnf.append(cl)
        for ev in range(1, m_edges + 1):
            wcnf.append([-ev], weight=1)
        with RC2(wcnf) as rc2:
            model = rc2.compute()
            assert model is not None
            c_sat = rc2.cost
        assert c_milp == c_sat, (m_blk, c_milp, c_sat)
        nu_ub = 20 * m_blk + 3
        chunks.append(
            {
                "m": m_blk,
                "edges": m_edges,
                "valid_frames": len(frames),
                "c_fix_lb_milp": c_milp,
                "c_fix_lb_sat": c_sat,
                "nu_ub_per_unit": nu_ub,
                "tau_ub_num": 61 * m_blk + 9,
                "tau_ub_den": 3,
                "int_slope_lb": c_milp - nu_ub,
                "frac_slope_lb_num": 3 * c_milp - (61 * m_blk + 9),
                "frac_slope_lb_den": 3,
            }
        )
    return {
        "graph_id": 3760,
        "v0": v0,
        "v1": v1,
        "collar_port_perm": list(PLANAR_PERM),
        "pm_count": len(pms),
        "pq_port_pairs_present": len(pq_counts),
        "single_block_frames": len(base_min),
        "chunks": chunks,
    }


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    data = compute_chunks(max_m=6)
    out_path = ROOT / "results" / "chunk468.json"
    text = json.dumps(data, indent=2) + "\n"
    if mode == "--write":
        out_path.write_text(text)
    elif mode == "--check":
        assert out_path.read_text() == text, "chunk468.json mismatch"
    else:
        raise SystemExit("usage: chunk468.py [--check|--write]")
    print("chunk468: PASS (dual HiGHS + PySAT RC2 verified)")
    for c in data["chunks"]:
        print(
            f"  m={c['m']}: E={c['edges']}, c_fix>={c['c_fix_lb_milp']} "
            f"| nu_ub={c['nu_ub_per_unit']}, tau_ub={c['tau_ub_num']}/3 "
            f"| int_slope>={c['int_slope_lb']}, frac_slope>={c['frac_slope_lb_num']}/3"
        )


if __name__ == "__main__":
    main()
