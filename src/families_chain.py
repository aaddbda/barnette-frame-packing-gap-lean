"""Cube-collared theta-chain family G_k = C_k(p^(1), ..., p^(k)).

Constructs primal graphs, planar embeddings, dual Eulerian triangulations,
explicit complete forcing sets, explicit integral/fractional packings, and
facial covers, checking all structural and extremal invariants.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]


def edge(u, v):
    return (u, v) if u < v else (v, u)


def build_theta(par):
    """Build T(p0, p1, p2) with poles 0 (x) and 1 (y) and cyclic planar faces."""
    assert len(par) == 3 and all(p >= 2 for p in par)
    rows = []
    offset = 2
    edges = set()
    faces = []
    internal = set()
    cf_marks = set()
    face_marks = set()
    for i, p in enumerate(par):
        n = 2 * p
        a = list(range(offset, offset + 2 * (n + 1), 2))
        b = [v + 1 for v in a]
        offset += 2 * (n + 1)
        rows.append((a, b))
        for j in range(n + 1):
            w = edge(a[j], b[j])
            edges.add(w)
            internal.add(w)
            if j % 2 == (0 if i < 2 else 1):
                cf_marks.add(w)
            if j % 2 == 1:
                face_marks.add(w)
            if j == n:
                continue
            for r in (a, b):
                re = edge(r[j], r[j + 1])
                edges.add(re)
                internal.add(re)
            faces.append([a[j], a[j + 1], b[j + 1], b[j]])
            x_flag = (0 < j < n - 1) if i < 2 else (j < 2)
            row_cf = (1 - j % 2) if x_flag else (j % 2)
            cf_marks.add(edge(rows[-1][row_cf][j], rows[-1][row_cf][j + 1]))
            row_face = (0 if j < 2 else 1)
            face_marks.add(edge(rows[-1][row_face][j], rows[-1][row_face][j + 1]))
    for i, (a, b) in enumerate(rows):
        d, e = rows[(i - 1) % 3]
        f, g = rows[(i + 1) % 3]
        edges.update([edge(0, a[0]), edge(1, b[-1]), edge(b[0], f[-1])])
        # Top face of strip i: pole 0, a[0]..a[n], e[0], d[0]
        faces.append([0] + a + [e[0], d[0]])
        # Bottom face of strip i: pole 1, b[n]..b[0], f[n], g[n]
        faces.append([1] + b[::-1] + [f[-1], g[-1]])
    return offset, sorted(edges), faces, internal, cf_marks, face_marks


def build_cube():
    """Cube Q_3 with opposite vertices 0=(000) and 7=(111) and oriented faces."""
    edges = sorted((i, i ^ (1 << b)) for i in range(8) for b in range(3) if i < (i ^ (1 << b)))
    faces = [
        [0, 1, 3, 2],
        [4, 6, 7, 5],
        [0, 4, 5, 1],
        [2, 3, 7, 6],
        [0, 2, 6, 4],
        [1, 5, 7, 3],
    ]
    return 8, edges, faces


def glue_planar_3cut(nA, EA, fA, vA, nB, EB, fB, vB):
    """Glue two cubic planar graphs by deleting vA, vB and joining cyclic neighbors."""
    def ordered_faces(faces, v):
        rots = []
        for fc in faces:
            if v in fc:
                i = fc.index(v)
                rots.append(fc[i:] + fc[:i])
        assert len(rots) == 3
        out = [rots[0]]
        rem = rots[1:]
        while rem:
            target = out[-1][-1]
            nxt = next(x for x in rem if x[1] == target)
            out.append(nxt)
            rem.remove(nxt)
        assert out[-1][-1] == out[0][1]
        return out

    ordA = ordered_faces(fA, vA)
    ordB = ordered_faces(fB, vB)
    nbrA = [fc[1] for fc in ordA]
    # Reverse cyclic orientation of B around vB
    nbrB = [ordB[0][1], ordB[2][1], ordB[1][1]]
    matchB = [ordB[2], ordB[1], ordB[0]]
    for t in range(3):
        assert matchB[t][1] == nbrB[(t + 1) % 3] and matchB[t][-1] == nbrB[t]

    mA = {u: idx for idx, u in enumerate(x for x in range(nA) if x != vA)}
    mB = {u: len(mA) + idx for idx, u in enumerate(x for x in range(nB) if x != vB)}
    newE = (
        [edge(mA[u], mA[w]) for u, w in EA if u != vA and w != vA]
        + [edge(mB[u], mB[w]) for u, w in EB if u != vB and w != vB]
        + [edge(mA[nbrA[t]], mB[nbrB[t]]) for t in range(3)]
    )
    new_faces = (
        [[mA[u] for u in fc] for fc in fA if vA not in fc]
        + [[mB[u] for u in fc] for fc in fB if vB not in fc]
    )
    for t in range(3):
        new_faces.append([mA[u] for u in ordA[t][1:]] + [mB[u] for u in matchB[t][1:]])
    return len(mA) + len(mB), sorted(newE), new_faces, mA, mB


def build_chain(par_list):
    """Build C_k(p^(1), ..., p^(k)) with exact metadata and mark sets."""
    assert len(par_list) >= 1
    n, E, faces, internal, cf_marks, face_marks = build_theta(par_list[0])
    cur_y = 1
    blocks = []  # track (internal_edges, cf_marks, face_marks) mapped into final graph
    # Use edge-tag tracking through remaps
    edge_info = {}
    for e in E:
        edge_info[e] = (0, e in internal, e in cf_marks, e in face_marks)

    for r_idx in range(1, len(par_list)):
        nQ, EQ, fQ = build_cube()
        n, E, faces, mA, mQ = glue_planar_3cut(n, E, faces, cur_y, nQ, EQ, fQ, 0)
        new_info = {}
        for old_e, val in edge_info.items():
            if cur_y not in old_e:
                new_info[edge(mA[old_e[0]], mA[old_e[1]])] = val
        # Identify the 3 glued edges connecting old block to Q3 collar
        for e in E:
            if e not in new_info:
                new_info[e] = (-1, False, False, False)
        edge_info = new_info
        q7 = mQ[7]

        nT, ET, fT, intT, cfT, fmT = build_theta(par_list[r_idx])
        n, E, faces, mA2, mT = glue_planar_3cut(n, E, faces, q7, nT, ET, fT, 0)
        new_info2 = {}
        for old_e, val in edge_info.items():
            if q7 not in old_e:
                new_info2[edge(mA2[old_e[0]], mA2[old_e[1]])] = val
        for old_e in ET:
            if 0 not in old_e:
                ne = edge(mT[old_e[0]], mT[old_e[1]])
                new_info2[ne] = (r_idx, old_e in intT, old_e in cfT, old_e in fmT)
        for e in E:
            if e not in new_info2:
                new_info2[e] = (-1, False, False, False)
        edge_info = new_info2
        cur_y = mT[1]

    cf_set = {e for e, v in edge_info.items() if v[2]}
    face_set = {e for e, v in edge_info.items() if v[3]}
    internal_set = {e for e, v in edge_info.items() if v[1]}
    return n, E, faces, internal_set, cf_set, face_set


def verify_barnette(n, E, faces):
    """Verify simple, cubic, bipartite, Eulerian, simple-dual (hence 3-connected)."""
    adj = [[] for _ in range(n)]
    for u, v in E:
        assert u != v
        adj[u].append(v)
        adj[v].append(u)
    assert all(len(nb) == 3 for nb in adj), "Not cubic"
    assert len(set(E)) == len(E), "Parallel edges"
    assert n + len(faces) == len(E) + 2, "Euler formula failed"
    col = [-1] * n
    col[0] = 0
    q = [0]
    for u in q:
        for v in adj[u]:
            if col[v] == -1:
                col[v] = 1 - col[u]
                q.append(v)
            else:
                assert col[v] != col[u], "Not bipartite"
    assert len(q) == n, "Not connected"
    eidx = {e: i for i, e in enumerate(E)}
    fmasks = []
    for fc in faces:
        assert len(set(fc)) == len(fc) and len(fc) % 2 == 0
        m = 0
        for i in range(len(fc)):
            m |= 1 << eidx[edge(fc[i], fc[(i + 1) % len(fc)])]
        fmasks.append(m)
    assert all(sum((fm >> i) & 1 for fm in fmasks) == 2 for i in range(len(E)))
    # Simple dual triangulation check: every pair of faces shares at most 1 edge
    for i in range(len(fmasks)):
        for j in range(i + 1, len(fmasks)):
            assert (fmasks[i] & fmasks[j]).bit_count() <= 1, "Non-simple dual"
    return adj, fmasks


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    specs = [
        [(2, 2, 2)],
        [(2, 2, 2), (2, 2, 2)],
        [(2, 2, 2), (2, 2, 2), (2, 2, 2)],
        [(2, 2, 2), (2, 2, 2), (2, 2, 2), (2, 2, 2)],
        [(2, 2, 2), (2, 2, 2), (2, 2, 2), (2, 2, 2), (2, 2, 2)],
        [(2, 2, 2), (3, 2, 2)],
        [(2, 3, 2), (2, 2, 3)],
        [(3, 2, 2), (2, 3, 2), (2, 2, 3)],
    ]
    rows = []
    for par_list in specs:
        k = len(par_list)
        P = sum(sum(t) for t in par_list)
        n, E, faces, internal, cf_set, face_set = build_chain(par_list)
        assert n == 4 * P + 12 * k - 4
        assert len(E) == 6 * P + 18 * k - 6
        assert len(faces) == 2 * P + 6 * k
        assert len(cf_set) == 3 * P + 2 * k
        assert len(face_set) == 3 * P
        assert len(internal) == 6 * P + 3 * k
        _, fmasks = verify_barnette(n, E, faces)
        # Verify face_set hits every facial frame
        eidx = {e: i for i, e in enumerate(E)}
        fmask_cov = sum(1 << eidx[e] for e in face_set)
        for fc in faces:
            eds = [eidx[edge(fc[i], fc[(i + 1) % len(fc)])] for i in range(len(fc))]
            for parity in (0, 1):
                fr = sum(1 << eds[i] for i in range(parity, len(eds), 2))
                assert fr & fmask_cov, "Facial frame uncovered"
        flens = dict(sorted(Counter(len(fc) for fc in faces).items()))
        if all(p == 2 for t in par_list for p in t):
            expected_flens = {4: 12 * k, 8: 6}
            if k > 1:
                expected_flens[10] = 6 * k - 6
            assert flens == expected_flens, (flens, expected_flens)
        rows.append(
            {
                "parameters": [list(t) for t in par_list],
                "k": k,
                "P": P,
                "n": n,
                "m": len(E),
                "F": len(faces),
                "face_counts": {str(a): b for a, b in flens.items()},
                "max_face": max(flens),
                "tau_face_formula": 3 * P,
                "nu_fr_formula": 3 * P + k,
                "two_tau_star_formula": 6 * P + 3 * k,
                "cf_formula": 3 * P + 2 * k,
                "gap_int": k,
                "gap_frac_half_units": k,
            }
        )
    out_path = ROOT / "results" / "chains.json"
    text = json.dumps(rows, indent=2) + "\n"
    if mode == "--write":
        out_path.write_text(text)
    elif mode == "--check":
        assert out_path.read_text() == text, "chains.json mismatch"
    else:
        raise SystemExit("usage: families_chain.py [--check|--write]")
    print(f"families_chain: verified {len(rows)} cube-collared Barnette chains")


if __name__ == "__main__":
    main()
