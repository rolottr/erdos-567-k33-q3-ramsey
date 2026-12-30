import hashlib
import json
import sys
from itertools import combinations
from fractions import Fraction
from pathlib import Path


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def multiplication(q, modulus):
    def mul(a,b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= modulus
        return c
    tab = [[mul(i,j) for j in range(q)] for i in range(q)]
    require(all(len(set(row)) == q for row in tab[1:]), "no zero divisors")
    return tab


def check(h, modulus, fault=False, calibration=False):
    m = 2*h+1
    q = 2**m
    sigma = 2**(h+1)
    tab = multiplication(q,modulus)
    def power(x,n):
        z = 1
        while n:
            if n & 1:
                z = tab[z][x]
            n >>= 1
            x = tab[x][x]
        return z
    def trace(x):
        z = 0
        for _ in range(m):
            z ^= x
            x = tab[x][x]
        return z
    xx = range(q)
    def pair(x,u,s):
        return f[x]^f[u]^tab[x^u][s]^g[s]
    f = [power(x,sigma+2) for x in xx]
    g = [power(x,sigma) for x in xx]
    require(all(g[g[x]] == tab[x][x] for x in xx), "Frobenius")
    w = range(2**h,2**(h+1))
    yy = [i for i in xx if g[i] < q//2]
    if fault:
        yy.append(next(i for i in xx if g[i]==q//2))
    products = {tab[a][b] for a in w for b in w}
    values = {pair(0,0,i^j) for i in yy for j in yy}
    require(not (products & values), "top_coefficient_collision")
    if calibration:
        return
    size = len(yy)*len(w)
    require(8*size**2 == q**3, "independent slice size")
    for t in range(1,q):
        allowed = {tab[f[t]][z] for z in xx if trace(z)==1}
        differences = {g[s]^tab[t][s] for s in xx}
        require({f[t]^z for z in differences} == allowed, "trace coset")
        require(all(f[x]^f[x^t] in allowed for x in xx), "translate")
    # Attempt to avoid all between-fiber edges via weights a(x)=x^((sigma+2)/2).
    a = [power(x,(sigma+2)//2) for x in xx]
    hit = next(((x,u,s) for x,u in combinations(range(1,q),2) for s in xx
                if pair(x,u,s) == tab[a[x]][a[u]]),None)
    require(hit is not None, "monomial repair obstruction")
    ratio = Fraction(size*size,(q*q+1)*(q-1))
    print("q",q,"size",size,"square/order",ratio,"%.7f" % float(ratio),"hit",hit)
    if q==8:
        # Full cone, including the direction at infinity. Generate the
        # adjacency masks from the unsimplified symplectic equation.
        labels = [(1,x,y,f[x]^tab[x][y]^g[y]) for x in xx for y in xx]+[(0,0,0,1)]
        vertices = [(v,c) for v in labels for c in range(1,q)]
        rows = []
        for (x,a) in vertices:
            mask = 0
            for j,(y,b) in enumerate(vertices):
                dot = tab[x[0]][y[3]]^tab[x[3]][y[0]]^tab[x[1]][y[2]]^tab[x[2]][y[1]]
                if dot == tab[a][b]:
                    mask |= 1<<j
            rows.append(mask)
        require(all(bin(r).count("1") == q*q for r in rows), "cone degree")
        for i,j in combinations(range(len(rows)),2):
            c = rows[i] & rows[j]
            once = twice = three = 0
            while c:
                v = (c & -c).bit_length()-1
                c &= c-1
                three |= twice & rows[v]
                twice |= once & rows[v]
                once |= rows[v]
            require(three & ~((1<<i)|(1<<j)) == 0, "triple intersection")
        print("triple audit",len(rows),"vertices")
    return size


def main():
    if "--self-test" in sys.argv:
        check(1,11, "--control" not in sys.argv, True)
        print("CONTROL_OK")
        return
    sizes = [check(h,p) for h,p in [(1,11),(2,37),(3,131)]]
    manifest = dict(script="verify.py",script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    constants=dict(small=str(sizes[0]),large=str(sizes[-1])))
    Path(__file__).with_name("constants.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")


if __name__ == "__main__":
    main()
