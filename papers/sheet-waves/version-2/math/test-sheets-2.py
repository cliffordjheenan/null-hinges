"""SECOND TEST OF THE SHEET THEOREM, 2026-12-23. Written after the first run of test-sheets.py, whose control "one corner of one sheet moved" broke the light-like equation and no other.
NEW PREDICTION, written before this run. (D) The corners p_i(n) may differ from sheet to sheet. Slab n is laid out flat with lower corners at height v = m + w_i + a_n(i) and upper ones at m + w_i + b_(n+1)(i).
All equations hold if and only if, in every sheet, phi_n = a_n - b_n is cotangent-harmonic in that sheet's OWN triangles; the other equations hold for every a, b, p, as long as the blocks of the slab do not fold over.
(E) Homogeneous sheets, p_i(n) = P_n c_i with v = c^T P^T P' c/2, are the case of (D) with phi_n quadratic: then the left side is proportional to tr(h^-1 J).
(K) Kuhn cut: the determinant of a block is multiplied by 1 or 1 + phi(x') - phi(x). Steps below 1: equations as in (A), (B). Steps above 1: they fail.
REFUTED BY: an inexact zero in "other", a ratio other than 1/2 in (D), a nonzero light-like equation with a harmonic phi in (D).  CONTROLS: phi harmonic for the neighbouring sheet's triangles; Kuhn steps above 1."""
import importlib.util, sys, random
sp=importlib.util.spec_from_file_location('ts','test-sheets.py'); ts=importlib.util.module_from_spec(sp); sp.loader.exec_module(ts)
from regge import *
from itertools import permutations
def folds(S,P):   # sign of every block's determinant from positions (u is n, p, v); v drops out for blocks with a light-like edge
    neg=0
    for q in S:
        X=[(P[n][i][0],P[n][i][1],Fr(m),Fr(n)) for i,m,n in q]; neg+= inv4(X)<=0
    return neg
def inv4(X):
    M=[[X[k][j]-X[0][j] for j in range(4)] for k in range(1,5)]
    try: return abs(inv(M)[1])
    except ZeroDivisionError: return 0
def oriented(S,P,T):   # mixed determinants det(p_i1 - p_i0, p_i2 - p_i1) with each edge taken in its own sheet, all of the sign of the triangle
    bad=0
    for q in S:
        e=[]; 
        for a,b in zip(q,q[1:]):
            if a[0]!=b[0]: n=a[2]; e.append((P[n][b[0]][0]-P[n][a[0]][0],P[n][b[0]][1]-P[n][a[0]][1]))
        d=e[0][0]*e[1][1]-e[0][1]*e[1][0]; t=[P[1][i] for i in sorted({v[0] for v in q})]; d0=(t[1][0]-t[0][0])*(t[2][1]-t[1][1])-(t[1][1]-t[0][1])*(t[2][0]-t[1][0]); bad+= d*d0<=0
    return bad
job=sys.argv[1]; seed=int(sys.argv[3]) if len(sys.argv)>3 else 1; rng=random.Random(100+seed)
if job=='D':
    kind=sys.argv[2]; P0,T,inner=ts.net(kind,rng)
    while True:
        P={n:[(x+Fr(rng.randint(-10,10),100),y+Fr(rng.randint(-10,10),100)) for x,y in P0] for n in(0,1,2)}; S=ts.staircase(T,(-2,-1,0,1),(0,1))
        if oriented(S,P,T)==0: break
    N=len(P0); r=lambda z:{i:Fr(rng.randint(-1000,1000),1000)*z for i in range(N)}
    def go(name,phi,PL):
        b=r(20); a={i:b[i]+phi[i] for i in b}; A={0:r(5),1:a}; Bb={1:b,2:r(5)}
        def s(X,Y):
            if X[2]>Y[2]: X,Y=Y,X
            (i,m,n),(j,M,K)=X,Y; p,q=P[n][i],P[K][j]; d=(p[0]-q[0])**2+(p[1]-q[1])**2
            return d if n==K else d-2*(M-m+Bb[K][j]-A[n][i])
        E={tuple(sorted((x,y))) for q in S for x in q for y in q if x<y and ((inner[0],0,1) in (x,y))}; R,_=equations(S,s,E); null=[e for e in R if e[0][0]==e[1][0] and e[0][2]==e[1][2]]; oth=[R[e] for e in R if e not in null and R[e] is not None]
        L=ts.lap(P[1],T,phi,inner[0])[0]; print(f'{kind} seed {seed} {name}: other {len(oth)}, not zero {sum(x!=0 for x in oth)}; light-like {[str(R[e])[:12] for e in null]}; ratio to half the cotangent sum of its own sheet {[str(R[e]/L*2)[:8] if L else "0/0" for e in null]}',flush=True)
    go('(D) random phi',r(10),P); go('(D) phi harmonic in its own sheet',ts.harmonic(P[1],T,inner,rng,10),P); go('CONTROL harmonic in the next sheet',ts.harmonic(P[2],T,inner,rng,10),P)
if job=='K':
    c=[(Fr(1),Fr(0)),(Fr(-1,3),Fr(1)),(Fr(-2,3),Fr(-1)),(Fr(0),Fr(0))]
    def cells(): 
        for x in [(a,b,g,d) for a in(-1,0) for b in(-1,0) for g in(-1,0) for d in(0,1)]:
            for o in permutations(range(4)):
                y=list(x); ch=[tuple(y)]
                for i in o: y[i]+=1; ch.append(tuple(y))
                yield tuple(ch)
    S=list(cells()); key=lambda x:(x[0]-x[2],x[1]-x[2],x[3]); pos=lambda x:tuple(sum(x[a]*c[a][k] for a in range(4)) for k in(0,1)); v=lambda x:Fr(x[0]+x[1]+x[2]-x[3],3)
    for size in (Fr(9,10),Fr(3)):
        ph={}; f=lambda x:ph.setdefault(key(x),Fr(rng.randint(0,1000),1000)*size)
        def s(X,Y):
            if X[3]>Y[3]: X,Y=Y,X
            p,q=pos(X),pos(Y); d=(p[0]-q[0])**2+(p[1]-q[1])**2; return d if X[3]==Y[3] else d-2*(v(Y)-v(X)-f(X))
        O=(0,0,0,1); E={tuple(sorted((a,b))) for q in S for a in q for b in q if a<b and O in(a,b)}
        try: R,_=equations(S,s,E); null=[e for e in R if sorted([abs(z) for z in map(lambda a,b:a-b,*e)])==[0,1,1,1] and e[0][3]==e[1][3]]; oth=[R[e] for e in R if e not in null and R[e] is not None]; print(f'(K) Kuhn cut, phi in [0,{size}]: other {len(oth)}, not zero {sum(x!=0 for x in oth)}, largest {max(abs(float(x)) for x in oth):.1e}; light-like {[round(float(R[e]),4) for e in null if R[e] is not None]}')
        except (AssertionError,ZeroDivisionError,ArithmeticError,ValueError) as e: print('(K) Kuhn cut, size',size,'STOPPED:',type(e).__name__,e)
