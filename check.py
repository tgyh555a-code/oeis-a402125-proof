"""Independent direct deck simulation and exact checks of the finite identities."""
from pathlib import Path
from array import array
from fractions import Fraction as F
from math import isqrt
import json
import re

ROOT = Path(__file__).resolve().parent


def require(p, msg):
    if not p:
        raise ArithmeticError(msg)


def simulate(n, d):
    # A new label cannot be read before its own index. The extra suffix also
    # makes even the largest requested insertion an ordinary list insertion.
    size = isqrt(d*n)+1
    deck = [list(range(i, min(i+size, d*n+2))) for i in range(1, d*n+2, size)]
    last = array('I', [0])*(n+1)
    visits = array('I', [0])*(n+1)
    rows = [array('I')]
    gaps = [0]
    new = []
    sample = []
    for t in range(1,n+1):
        a = deck[0].pop(0)
        if not deck[0]:
            deck.pop(0)
        age = t - last[a]
        last[a] = t
        visits[a] += 1
        r = visits[a]
        if r == len(rows):
            rows.append(array('I'))
            gaps.append(0)
        require(a == len(rows[r])+1, ("order",d,t,r,a))
        if d == 1:
            require(age > gaps[r], ("gap monotonicity",t,a,r))
        gaps[r] = age
        rows[r].append(t)
        if t <= 10000:
            sample.append(a)
        if t in (10,100,1000,10000,100000,1000000):
            new.append((t,len(rows[1])))
        depth = d*age
        for i,b in enumerate(deck):
            if depth <= len(b):
                b.insert(depth,a)
                if len(b) >= 2*size:
                    deck.insert(i+1,b[size:])
                    del b[size:]
                break
            depth -= len(b)
        else:
            raise ArithmeticError("insufficient deck length")
    return rows,new,sample


def verify_rows(rows,d,n):
    # At each step of rank h, update a Fenwick tree of reading ranks.
    fen = [0]*len(rows)
    rank = array('I',[0])*(n+1)
    for r,row in enumerate(rows[1:],1):
        for t in row:
            rank[t] = r
    counts = [0]*len(rows)
    for t,r in enumerate(rank[1:],1):
        require(r>0,"missing step")
        a = counts[r]
        counts[r] += 1
        if r > 1:
            i = r-1
            total = 0
            while i:
                total += fen[i]
                i -= i & -i
            require(total == d*rows[r-1][a] + r-1, ("count identity",d,t))
        i = r
        while i<len(fen):
            fen[i] += 1
            i += i & -i
    tests = 0
    if d==1:
        for r in range(2,len(rows)//2+1):
            if 2*r>=len(rows):
                break
            for m in range(1,len(rows[2*r])//4+1):
                j,i = 4*m-1,3*m-1
                G = rows[2*r][j]-rows[2*r-1][j]
                if rows[2*r][2*m] <= rows[r][j]:
                    require(G>=m*r, ("large gap",r,m))
                    continue
                prev = 0
                for s in range(1,r+1):
                    diff = rows[s][j]-rows[s][i]
                    require(G*(diff-prev)>=m*diff, ("spread",m,r,s))
                    prev = diff
                    tests += 1
                require(r*G**r>=m*(G+m)**(r-1),("growth",r,m))
    return tests


def entropy(v,w):
    # Formal linear combinations of logarithms of primes, with rational coefficients.
    require(v>=0 and w>=0 and (not v or w>0),"outside entropy domain")
    a = {0:w-v}
    if not v:
        return a
    ratio = v/w
    for num,sign in ((ratio.numerator,1),(ratio.denominator,-1)):
        i = 2
        while i*i<=num:
            while num%i==0:
                a[i] = a.get(i,0)+sign*v
                num //= i
            i+=1
        if num>1:
            a[num] = a.get(num,0)+sign*v
    return a


def check_entropy():
    cases = 0
    for d in (1,2,3,5):
        for b,H in [(F(2,5),F(2,5)),(F(1,6),F(7,12)),(F(3,41),F(17,18))]:
            for m in range(11):
                for k in range(m+1):
                    x,z = F(m,10), F(k,10*d)
                    a = 1+b/d
                    terms = [(1,entropy(z,H*b/d)),(1,entropy(x,H)),
                             (-1,entropy(x+z,a*H)),(1,entropy(x+z,a*x))]
                    if x:
                        terms.append((-x/d,entropy(d*z/x,b)))
                    for key in set().union(*(e.keys() for _,e in terms)):
                        require(sum(c*e.get(key,0) for c,e in terms)==0,("entropy",d,b,H,x,z))
                    cases += 1
    return cases


def run():
    known = [int(s.split()[1]) for s in (ROOT/'sources/A402125-b.txt').read_text('utf8').splitlines()
             if s.strip() and not s.startswith('#')]
    require(len(known)==10000, "OEIS sample length")
    report = {"exact_entropy_checks":check_entropy(),"runs":[]}
    for d,n in ((1,1000000),(2,100000),(3,100000),(5,100000)):
        rows,new,sample = simulate(n,d)
        tests = verify_rows(rows,d,n)
        if d==1:
            require(known==sample,"OEIS b-file mismatch")
            tex = (ROOT/'A402125.tex').read_text('utf8')
            triples = [tuple(map(int, p)) for p in re.findall(r"(\d+)/(\d+)/(\d+)", tex.split(r"\end{tikzpicture}", 1)[0])]
            expected = [(i, label, sample[:i].count(label)) for i, label in enumerate(sample[:15], 1)]
            require(triples==expected, "Figure 1 step/label/rank mismatch")
            require([v for _,v in new]==[5,42,401,3993,39961,399523],"K at powers of 10")
        rec = dict(d=d,N=n,K=len(rows[1]),max_rank=len(rows)-1,K_checkpoints=new,
                   first_ten_counts=[len(row) for row in rows[1:11]],spread_checks=tests)
        report['runs'].append(rec)
        print(rec,flush=True)
    (ROOT/'checks.json').write_text(json.dumps(report,indent=2)+"\n",encoding='utf8')


if __name__=="__main__":
    run()
