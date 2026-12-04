"""Compare CQL output (oracle/expected/<ex>.json) with a paper table (oracle/paper-tables/<ex>.json)
up to renaming of row IDs and labelled nulls.

Checks, per example: (1) column sets per entity, (2) row counts per entity, (3) multiset of
attribute values per column (labelled nulls abstracted to NULL), (4) a full isomorphism: bijections
on row IDs per entity and on labelled nulls preserving every attribute and foreign-key cell.
Usage: python3 compare.py <example> [<cql instance name>]   (prints a report, exit 1 on mismatch)
"""
import json
import sys
from collections import Counter
from pathlib import Path

ORACLE = Path(__file__).resolve().parent.parent


def is_cql_null(v):
    return v.startswith("?") and v[1:].isdigit()


def main(ex, inst):
    paper = json.load(open(ORACLE / "paper-tables" / f"{ex}.json"))
    cql = json.load(open(ORACLE / "expected" / f"{ex}.json"))
    if cql["error"]:
        print("CQL ERROR:", "\n".join(cql["error"][:5]))
        return 1
    P, C = paper["tables"], cql["instances"][inst]
    fks, pnulls = paper["fks"], set(paper["nulls"])
    ok = True
    lines = []
    if set(P) != set(C):
        lines.append(f"entities differ: paper {sorted(P)} vs cql {sorted(C)}")
        return report(lines, False)
    for en in sorted(P):
        pc, cc = set(P[en]["columns"]) - {"ID"}, set(C[en]["columns"]) - {"ID"}
        if pc != cc:
            ok = False
            lines.append(f"{en}: columns differ paper {sorted(pc)} vs cql {sorted(cc)}")
        pn, cn = len(P[en]["rows"]), len(C[en]["rows"])
        lines.append(f"{en}: rows paper={pn} cql={cn} {'OK' if pn == cn else 'MISMATCH'}")
        ok &= pn == cn
        for col in sorted(pc & cc):
            if col in fks.get(en, {}):
                continue
            pi, ci = P[en]["columns"].index(col), C[en]["columns"].index(col)
            pm = Counter("NULL" if r[pi] in pnulls else r[pi] for r in P[en]["rows"])
            cm = Counter("NULL" if is_cql_null(r[ci]) else r[ci] for r in C[en]["rows"])
            same = pm == cm
            ok &= same
            lines.append(f"  {en}.{col} value multiset {'OK' if same else 'MISMATCH'}"
                         + ("" if same else f": paper {dict(pm)} cql {dict(cm)}"))
    iso = find_iso(P, C, fks, pnulls)
    if iso is None:
        ok = False
        lines.append("isomorphism (IDs + nulls, preserving attributes and FKs): NONE FOUND")
    else:
        phi, psi = iso
        lines.append("isomorphism found (paper -> CQL):")
        for en in sorted(phi):
            lines.append(f"  {en}: " + ", ".join(f"{k}->{v}" for k, v in sorted(phi[en].items())))
        if psi:
            lines.append("  nulls: " + ", ".join(f"{k}->{v}" for k, v in sorted(psi.items())))
    return report(lines, ok)


def report(lines, ok):
    print("\n".join(lines))
    print("RESULT:", "MATCH" if ok else "MISMATCH")
    return 0 if ok else 1


def find_iso(P, C, fks, pnulls):
    rows = {en: {r[0]: dict(zip(P[en]["columns"], r)) for r in P[en]["rows"]} for en in P}
    crow = {en: {r[0]: dict(zip(C[en]["columns"], r)) for r in C[en]["rows"]} for en in C}
    todo = [(en, rid) for en in sorted(rows) for rid in rows[en]]

    def bind(m, inv, a, b):  # injective partial map; returns False on conflict
        if a in m:
            return m[a] == b
        if b in inv:
            return False
        m[a], inv[b] = b, a
        return True

    def go(i, phi, phinv, psi, psinv):
        if i == len(todo):
            return phi, psi
        en, rid = todo[i]
        for cid in crow[en]:
            ph = {k: dict(v) for k, v in phi.items()}
            phv = {k: dict(v) for k, v in phinv.items()}
            ps, psv = dict(psi), dict(psinv)
            good = bind(ph[en], phv[en], rid, cid)
            for col, pv in rows[en][rid].items():
                if not good or col == "ID":
                    continue
                cv = crow[en][cid].get(col)
                if cv is None:
                    good = False
                elif col in fks.get(en, {}):
                    tgt = fks[en][col]
                    good = bind(ph[tgt], phv[tgt], pv, cv)
                elif pv in pnulls:
                    good = is_cql_null(cv) and bind(ps, psv, pv, cv)
                else:
                    good = (not is_cql_null(cv)) and pv == cv
            if good:
                res = go(i + 1, ph, phv, ps, psv)
                if res:
                    return res
        return None

    empty = {en: {} for en in rows}
    return go(0, empty, {en: {} for en in rows}, {}, {})


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
