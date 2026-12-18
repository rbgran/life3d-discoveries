#!/usr/bin/env python3
"""Independent, dependency-free LRAT checker (RUP additions + deletions).

Usage: check_lrat.py FORMULA.cnf PROOF.lrat
Exit 0 and prints 's VERIFIED' iff every added clause is RUP w.r.t. the hinted clauses
(checked in the given hint order by unit propagation) and the empty clause is derived.
RAT steps (negative hints) are rejected: the CaDiCaL proofs checked here contain none.
"""
import sys

def read_cnf(path):
    cls, cur = [], []
    with open(path) as f:
        for line in f:
            if not line.strip() or line[0] in "cp":
                continue
            for tok in line.split():
                v = int(tok)
                if v == 0:
                    cls.append(cur); cur = []
                else:
                    cur.append(v)
    if cur:
        raise SystemExit("c unterminated clause in CNF")
    return cls

def main():
    cnf, proof = sys.argv[1], sys.argv[2]
    db = {}          # id -> clause (tuple)
    watch = {}       # literal -> set of ids of clauses containing it (for occurrence lookup)
    for i, c in enumerate(read_cnf(cnf), 1):
        db[i] = tuple(c)
        for l in c:
            watch.setdefault(l, set()).add(i)
    derived_empty = False
    n_add = n_del = 0

    def fail(msg):
        print("s NOT VERIFIED:", msg)
        sys.exit(1)

    with open(proof) as f:
        for ln, line in enumerate(f, 1):
            t = line.split()
            if not t:
                continue
            cid = int(t[0])
            if len(t) > 1 and t[1] == "d":
                ids = [int(x) for x in t[2:]]
                if ids[-1] != 0:
                    fail(f"line {ln}: deletion not terminated")
                for d in ids[:-1]:
                    if d in db:
                        for l in db[d]:
                            watch[l].discard(d)
                        del db[d]
                n_del += 1
                continue
            zeros = [i for i, x in enumerate(t) if x == "0"]
            if len(zeros) != 2 or zeros[1] != len(t) - 1:
                fail(f"line {ln}: malformed addition")
            lits = [int(x) for x in t[1:zeros[0]]]
            hints = [int(x) for x in t[zeros[0] + 1:-1]]
            if cid in db:
                fail(f"line {ln}: clause id {cid} reused")
            if any(h <= 0 for h in hints):
                fail(f"line {ln}: negative (RAT) hint not supported")
            # RUP check: assume negation of lits, propagate along hints, expect conflict.
            val = {}   # var -> bool
            def assign(l):
                v = abs(l)
                want = l > 0
                if v in val:
                    return None if val[v] == want else False
                val[v] = want
                return True
            conflict = False
            for l in lits:
                if assign(-l) is False:
                    conflict = True   # clause is a tautology: trivially RUP
                    break
            if not conflict:
                for h in hints:
                    if h not in db:
                        fail(f"line {ln}: hint {h} not a live clause")
                    c = db[h]
                    unassigned = []
                    satisfied = False
                    for l in c:
                        v = abs(l)
                        if v not in val:
                            unassigned.append(l)
                        elif val[v] == (l > 0):
                            satisfied = True
                            break
                    if satisfied:
                        continue
                    if len(unassigned) == 0:
                        conflict = True
                        break
                    if len(unassigned) > 1:
                        fail(f"line {ln}: hint clause {h} is not unit")
                    assign(unassigned[0])
                if not conflict:
                    fail(f"line {ln}: hints do not yield a conflict")
            db[cid] = tuple(lits)
            for l in lits:
                watch.setdefault(l, set()).add(cid)
            n_add += 1
            if not lits:
                derived_empty = True
                break
    if not derived_empty:
        fail("empty clause never derived")
    print(f"c additions checked: {n_add}, deletions: {n_del}")
    print("s VERIFIED")
    sys.exit(0)

if __name__ == "__main__":
    main()
