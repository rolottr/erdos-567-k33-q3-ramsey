from itertools import combinations, product
from pathlib import Path
from math import isqrt
import hashlib
import json
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def polar(q):
    def form(v):
        x,y,u,w,z = v
        return (x*y+u*w-z*z) % q
    def add(x,y,t):
        return tuple((a+t*b) % q for a,b in zip(x,y))
    def normalize(x):
        a = next(i for i in x if i)
        return tuple(i*pow(a,-1,q) % q for i in x)
    points = [v for v in product(range(q),repeat=5) if any(v) and not form(v) and v == normalize(v)]
    index = {x:i for i,x in enumerate(points)}
    blocks = set()
    for i,j in combinations(range(len(points)),2):
        x,y = points[i], points[j]
        if not form(add(x,y,1)):
            blocks.add(tuple(sorted([j]+[index[normalize(add(x,y,t))] for t in range(q)])))
    return len(points), sorted(blocks)


def support(n, blocks, cap):
    b = len(blocks[0])
    a = len(blocks)
    incidence = [0]*n
    neighbors = [0]*n
    line = {}
    for i,s in enumerate(blocks):
        require(len(set(s)) == len(s) == b, "block size")
        for x in s:
            incidence[x] += 1
        for x,y in combinations(s,2):
            require((x,y) not in line, "linearity")
            line[x,y] = i
            neighbors[x] |= 1<<y
            neighbors[y] |= 1<<x
    peak = 0
    for s in blocks:
        mask = sum(1<<x for x in s)
        for x in range(n):
            if x not in s:
                number = bin(neighbors[x] & mask).count("1")
                peak = max(peak,number)
                require(number <= cap, "outside cap")
    mass = sum(r*r for r in incidence)
    require(a*b == sum(incidence), "first moment")
    require((a*b)**2 <= n*mass, "second moment")
    require((b-1)*mass <= a*(cap*n+b*b), "outside charging")
    require(a*b*b*(b-1) <= n*(cap*n+b*b), "block count")
    return peak, neighbors, line


def test(q):
    n, blocks = polar(q)
    b = q+1
    require(n == (q+1)*(q*q+1) == len(blocks), "point and line counts")
    cap, rows, colors = support(n,blocks,1)
    # A nonlocal biclique is detected by either triple of vertices with
    # at least three common neighbors outside a single line configuration.
    line_masks = {sum(1<<x for x in h) for h in blocks}
    witness = None
    for x,y,z in combinations(range(n),3):
        common = rows[x] & rows[y] & rows[z]
        u = common & (common-1)
        if not (u & (u-1)):
            continue
        union = common | (1<<x) | (1<<y) | (1<<z)
        if union not in line_masks:
            witness = [x,y,z]+[i for i in range(n) if (common>>i)&1][:3]
            break
    require((witness is None) == (q%2==1), "triad")
    print("q", q, "n", n, "external cap", cap, "cross witness", witness)
    print("block count", len(blocks)*b*b*(b-1), "<=", n*(n+b*b),
          "slack fraction %.8f" % (1-len(blocks)*b*b*(b-1)/(n*(n+b*b))))
    return n


def scale(n, b):
    k = isqrt(n)+1
    r = 1
    while r**3 < 6*b*b:
        r *= 2
    a = n*(2*n+b*b)//(b*b*(b-1))
    require((r//2)**3 < 6*b*b <= r**3, "dyadic scale")
    require(3*a*b*r <= 72*n*k, "support crossover")
    require(n <= k*k <= 4*n, "square root scale")
    require((4*72*k)*(4*72*k+1) <= 4*(4*72+1)**2*n, "trim constant")


def main():
    if "--self-test" in sys.argv:
        # Three lines meet one base line from the same exterior point.
        fault = "--control" not in sys.argv
        data = [(0,1,2,3,4),(0,5,6,7,8),(1,5,9,10,11),(2,5,12,13,14)]
        support(15,data,2 if fault else 3)
        print("CONTROL_OK")
        return
    for q in (2,3,5):
        n = test(q)
    count = 0
    for k in (2,3,5,10,100,10**3,10**6):
        for v in (k**8-1,k**8,k**8+1):
            for b in (k**3,k**3+1,k**6-1,k**6):
                if v**3 <= b**8 and b**4 <= v**3:
                    scale(v,b)
                    count += 1
    print("crossover checks",count)
    manifest = dict(script="verify.py",script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                    constants=dict(points=str(n),tests=str(count)))
    Path(__file__).with_name("constants.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")


if __name__ == "__main__":
    main()
