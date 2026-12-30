import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from pathlib import Path


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def rows(vertices, test):
    data = [set() for _ in vertices]
    for i, j in combinations(range(len(vertices)), 2):
        if test(vertices[i], vertices[j]):
            data[i].add(j)
            data[j].add(i)
    return data


def free(data, case):
    masks = [sum(1 << x for x in row) for row in data]
    for x, y, z in combinations(masks, 3):
        c = x & y & z
        c &= c - 1
        if c & (c - 1):
            require(False, case)


def independent(data, chosen):
    return all(not (data[v] & chosen) for v in chosen)


def paths(data, groups):
    n = len(data)
    blocks = {}
    out = [dict() for _ in data]
    for x, row in enumerate(data):
        for y in row:
            if x < y:
                key = tuple(sorted((groups[x], groups[y])))
                b = blocks.setdefault(key, {})
                b.setdefault(x, set()).add(y)
                b.setdefault(y, set()).add(x)
    cap = 0
    for key, block in blocks.items():
        size = len(block)
        while block:
            v = min(block, key=lambda x: (len(block[x]), x))
            row = block.pop(v)
            cap = max(cap, len(row))
            require((len(row) // 3) ** 3 <= 2 * size ** 2, "star budget")
            for x in row:
                block[x].remove(v)
                out[v][x] = key
    e = sum(map(len, out))
    require(e * 2 == sum(map(len, data)), "edge orientation")
    mixed = sum(2 for row in out for x, y in combinations(row, 2) if row[x] != row[y])
    for k in (0, 1, isqrt(n), isqrt(n) + 1, n):
        require(k * e <= n * k * (k + cap) + mixed, "path bound")
    if n <= 5:
        alpha = max(len(s) for j in range(n + 1) for s in combinations(range(n), j)
                    if independent(data, set(s)))
        require(n <= (1 + max(map(len, data))) * alpha, "greedy")
    return [n, e, cap, mixed]


def fields(q):
    squares = {i*i % q for i in range(q)}
    d = min(set(range(q)) - squares)
    def norm(x, y):
        return (x*x - d*y*y) % q
    v = list(product(range(q), repeat=3))
    brown = rows(v, lambda x, y: ((x[0]-y[0])*(x[1]-y[1]) + (x[2]-y[2])**2) % q == d)
    w = [x for x in v if x[2]]
    png = rows(w, lambda x, y: norm(x[0]+y[0], x[1]+y[1]) == x[2]*y[2] % q)
    direction = next((a,b) for a,b in product(range(q), repeat=2) if norm(a,b) not in squares)
    line = {(i*direction[0] % q, i*direction[1] % q) for i in range(q)}
    b = {i for i,x in enumerate(v) if not x[0]}
    p = {i for i,x in enumerate(w) if x[:2] in line and x[2] in squares}
    for graph, chosen, size, labels in [(brown,b,q*q,v), (png,p,q*(q-1)//2,w)]:
        free(graph, "algebraic triple")
        require(len(chosen) == size and independent(graph, chosen), "slice")
        print("paths", q, paths(graph, [x[0] for x in labels]))
        r = Fraction(size*size, len(graph))
        print("slice²/N", r, "%.6f" % float(r))
    return len(b), len(p)


def grids():
    q = 5
    fiber = lambda c: [(x,y) for x,y in product(range(q), repeat=2) if (x*x-2*y*y-c)%q == 0][:3]
    xs, ys = fiber(2), fiber(4)
    require(len(xs) == len(ys) == 3, "secants")
    for (x,y),(u,v) in product(xs,ys):
        require((x*x-2*y*y+u*u-2*v*v-1)%q == 0, "Hermitian grid")
    print("unital", xs, ys)
    q = 3
    # Lines of rank-one differences have only three points here. Use two
    # disjoint triples in the rank-one cone incidence relation instead.
    matrices = list(product(range(q), repeat=4))
    def rank(x,y):
        a,b,c,d = [u-v for u,v in zip(x,y)]
        return (a*b-c*c-d*d) % q == 0
    graph = rows(matrices, rank)
    for i,j,k in combinations(range(len(graph)),3):
        t = sorted(graph[i] & graph[j] & graph[k])
        if len(t) >= 3:
            left, right = [matrices[u] for u in (i,j,k)], [matrices[u] for u in t[:3]]
            require(all(rank(x,y) for x,y in product(left,right)), "rank grid")
            print("rank", left, right)
            break
    else:
        require(False, "missing rank grid")
    # Two orthogonal symplectic planes in W and the two reguli on the
    # hyperbolic section of Q with quadratic form det(M)+z².
    rays = [(1,i) for i in range(q)]
    left = [a+(0,0) for a in rays]
    right = [(0,0)+a for a in rays]
    def alt(x,y):
        return (x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]) % q
    for x,y in product(left,right):
        require(alt(x,y)==0, "symplectic grid")
    for side in [left,right]:
        require(all(alt(x,y) for x,y in combinations(side,2)), "unique W lines")
    def tensor(a,b):
        return tuple(i*j % q for i,j in product(a,b)) + (0,)
    def form(x):
        return (x[0]*x[3] - x[1]*x[2] + x[4]**2) % q
    lines = rays+[(0,1)]
    L = [{tensor(a,b) for b in lines} for a in rays]
    R = [{tensor(a,b) for a in lines} for b in rays]
    require(all(form(x)==0 for h in L+R for x in h), "quadratic")
    require(all(len(s&t)==1 for s,t in product(L,R)), "dual Q grid")
    require(all(not s&t for side in [L,R] for s,t in combinations(side,2)), "unique Q points")
    print("W points", left, right, "Q lines", rays)


def scales():
    for q in [3,5,7,101,10007]:
        for p in (Fraction(1,2*q), Fraction(1,q), Fraction(2,q), Fraction(1)):
            n = p*q**3
            require((p*q**2)**2 == n*(p*q), "vertex crossover")
            require(q**15*p**9 == (q**7*p)*(q*p)**8, "edge crossover")
        print("q", q, "p=1/q", Fraction(1,q), "%.8f" % (1/q))
    for k in (1, 2, 10, 1000, 10**8):
        for n in (k*k, (k+1)**2-1):
            t = isqrt(n)+1
            require(n < t*t <= 4*n, "rounding")
            require((3*t)**3 >= 6*isqrt(n**3), "local orientation scale")


def main():
    if "--self-test" in sys.argv:
        fault = "--control" not in sys.argv
        data = rows(range(6), lambda x,y: x<3<=y and (fault or (x,y)!=(2,5)))
        free(data, "planted_K33")
        print("CONTROL_OK")
        return
    count = 0
    for n in range(1,6):
        edges = list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            data = rows(range(n), lambda x,y: mask & (1<<edges.index((x,y))))
            paths(data, [i//2 for i in range(n)])
            count += 1
    print("small graphs", count)
    for q in (3,5,7):
        b,p = fields(q)
    grids()
    scales()
    manifest = dict(script="verify.py", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    constants=dict(brown=str(b),norm=str(p),count=str(count)))
    Path(__file__).with_name("constants.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")


if __name__ == "__main__":
    main()
