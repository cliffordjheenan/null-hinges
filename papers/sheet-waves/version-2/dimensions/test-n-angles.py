"""THEOREM 3 WITH ORDINARY DIHEDRAL ANGLES: no null hinge lemma, no transport, no holonomy, and no code from regge_n.py. 2026-12-23.
The net is the irregular star of test-n.py for the same arguments (its generator is copied here), with the same phi and heights in job "random", so that the null edges can be compared with runs/n<dimension>-<seed>.txt.
The first runs drew phi one number short and so had other waves; they met the same criterion. Nothing else was changed.
METHOD. Every squared length is moved by a random amount of size z, so no hinge and no wall is null. In a simplex with Gram matrix g let F_ab = <d lambda_a, d lambda_b>, lambda the barycentric coordinates. At the hinge opposite the vertices a, b, with Gram determinant D,
F_aa F_bb - F_ab^2 = D/det g, so exp(i angle) = (-F_ab + i sqrt(-D)/sqrt(-det g)) / (sqrt(F_aa) sqrt(F_bb)); each wall belongs to two simplices, and its two roots multiply to sign(F_aa) times the root of the product of sizes. The product round the hinge is exp(-i eps), eps = t sqrt(-D).
Equation of the edge e: sum over hinges of t dD/ds_e, with dD = trace(adj G dG).
PREDICTION, written before the first run. As z -> 0: (A) the equations of all edges but the null ones tend to 0; (B) that of the null edge of step l tends to one overall sign times (d!/l) sum_j K_0j phi_j, K the finite-element stiffness matrix; both with an error proportional to z, for every direction of the move,
and with hinges on both sides of zero volume. With phi solving the finite-element equation (B) is 0. REFUTED BY a limit that differs, that depends on the direction, or an error that does not fall with z.
CONTROL THAT MUST FAIL: phi changed by 1/10 at one vertex of a null line; other equations must then stay away from 0.
PRE-RUN BLOCK  quantity: (A) largest other equation, (B) |null edge - exact|.  noise: C z, plus 10^-90 times the cancellation (at most about 1/z).  inputs: Fractions, 90 digits.  independence: evaluation and implementation; the net and the statement are shared.  null: 0 for (A); the control gives its size when the theorem does not apply.
criterion: a rate, error(1e-20)/error(1e-30) = 1e10 within a factor 100, no absolute threshold.  inference: a failure means Theorem 3, or the lemma behind regge_n.py, is wrong for strong waves.
Usage: test-n-angles.py dimension directions seed, as test-n.py (5 9 2)."""
import sys, math, random, mpmath as mp
from fractions import Fraction as Fr
from itertools import combinations as C
from math import factorial
mp.mp.dps = 90
def det(A):
    A=[list(map(Fr,r)) for r in A]; n=len(A); d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]!=0),None)
        if p is None: return Fr(0)
        if p!=i: A[i],A[p]=A[p],A[i]; d=-d
        d*=A[i][i]
        for r in range(i+1,n):
            f=A[r][i]/A[i][i]
            if f: A[r]=[x-f*y for x,y in zip(A[r],A[i])]
    return d
# ---- the net of test-n.py
def hull(D,d):
    F=[]
    for t in C(range(len(D)),d):
        M=[[D[t[i]][k]-D[t[0]][k] for k in range(d)] for i in range(1,d)]; side=[det([[x[k]-D[t[0]][k] for k in range(d)]]+M) for j,x in enumerate(D) if j not in t]; sg={x>0 for x in side if x!=0}; o=det([[-D[t[0]][k] for k in range(d)]]+M)
        if len(sg)==1 and o!=0 and (o>0)==next(iter(sg)): F.append(t)
    return F
def net(d,N,rng):
    while True:
        D=[]
        for _ in range(N): v=[rng.gauss(0,1) for _ in range(d)]; r=math.sqrt(sum(x*x for x in v)); D.append(tuple(Fr(round(100*x/r),100) for x in v))
        F=hull(D,d); fc={}
        for t in F:
            for r in C(t,d-1): fc[r]=fc.get(r,0)+1
        if F and all(v==2 for v in fc.values()) and {x for t in F for x in t}==set(range(N)):
            return [tuple([Fr(0)]*d)]+[tuple(x*r for x in v) for v in D for r in [Fr(rng.randint(70,150),100)]],[(0,)+tuple(x+1 for x in t) for t in F]
n,N,seed=map(int,sys.argv[1:4]); d=n-2; assert d>=2; rng=random.Random(seed); P,T=net(d,N,rng); M=len(P)
R=lambda z:{i:Fr(rng.randint(-1000,1000),1000)*z for i in range(M+1)}   # one draw more than there are corners, as in test-n.py
heights=lambda:{(i,m):Fr(3*m)+Fr(rng.randint(0,200),100) for i in range(M) for m in range(-2,3)}
f=[R(50),R(50),R(50)]; h1=heights()
# ---- the finite-element row of the corner 0, from volumes alone: grad(lambda_0).grad(lambda_i) by Cramer
def row():
    K={}
    for t in T:
        E=[[P[t[i]][k]-P[t[0]][k] for k in range(d)] for i in range(1,d+1)]; D=det(E); g=[[(-1)**(i+k)*det([[E[a][b] for b in range(d) if b!=k] for a in range(d) if a!=i])/D for k in range(d)] for i in range(d)]
        g=[[-sum(r[k] for r in g) for k in range(d)]]+g
        for i,x in enumerate(t): K[x]=K.get(x,0)+abs(D)/factorial(d)*sum(a*b for a,b in zip(g[0],g[i]))
    return K
K=row(); sol=dict(f[1]); sol[0]=-sum(K[i]*f[1][i] for i in K if i!=0)/K[0]
# ---- simplices at the vertex O = (corner 0, height 0, sheet 1)
O=(0,0,1); col=[tuple([(t[i],m) for i in range(j+1)]+[(t[i],m+1) for i in range(j,d+1)]) for t in map(sorted,T) for m in (-1,0) for j in range(d+1)]
S=[tuple(sorted(q)) for c in map(sorted,col) for u in (0,1) for j in range(len(c)) for q in [[(*v,u) for v in c[:j+1]]+[(*v,u+1) for v in c[j:]]] if O in q]
def equations(phi,h,z,direction,bump):
    U=random.Random(direction); J={}; lift=lambda x:phi[x[2]][x[0]]+(Fr(1,10) if bump and x==O else 0)
    def s(a,b):
        if a>b: a,b=b,a
        if (a,b) not in J:
            lo,up=(a,b) if a[2]<=b[2] else (b,a); x=sum((p-q)**2 for p,q in zip(P[a[0]],P[b[0]]))
            if lo[2]!=up[2]: x-=2*(h[up[:2]]-h[lo[:2]]-lift(lo))
            J[a,b]=mp.mpf(x.numerator)/x.denominator+z*mp.mpf(U.randint(-10**9,10**9))/10**9
        return J[a,b]
    G=lambda V:mp.matrix([[s(V[0],a) if a==b else (s(V[0],a)+s(V[0],b)-s(a,b))/2 for b in V[1:]] for a in V[1:]])
    F={}
    for q in S:
        g=G(q); I=g**-1; m=n+1; A=[[mp.mpf(0)]*m for _ in range(m)]
        for i in range(1,m):
            for j in range(1,m): A[i][j]=I[i-1,j-1]
        for i in range(1,m): A[0][i]=A[i][0]=-mp.fsum(A[i][1:])
        A[0][0]=-mp.fsum(A[0][1:]); F[q]=(A,mp.det(g)); assert F[q][1]<0
    H={}; E={}; near=[0,0]
    for q in S:
        for t in C(q,n-1):
            if O in t: H.setdefault(t,[]).append(q)
    for t,Q in H.items():
        g=G(t); D=mp.det(g); r=mp.sqrt(mp.mpc(-D)); Z=mp.mpc(1); wall={}
        for q in Q:
            a,b=[i for i in range(n+1) if q[i] not in t]; A,dg=F[q]; Z*=-A[a][b]+1j*r/mp.sqrt(-dg); wall.setdefault(q[b],[]).append(A[a][a]); wall.setdefault(q[a],[]).append(A[b][b])
        for v in wall.values(): assert len(v)==2 and v[0]*v[1]>0; Z/=mp.sqrt(v[0]*v[1])*mp.sign(v[0])
        w=-mp.log(Z)/(1j*r); assert abs(w.imag)<mp.mpf(10)**-25; w=w.real; near[D>0]+=abs(D)<mp.sqrt(z); A=D*g**-1
        for i in range(d):
            if O in (t[0],t[i+1]): e=(t[0],t[i+1]); E[e]=E.get(e,0)+w*mp.fsum(A[i,j] for j in range(d))
            for j in range(i+1,d):
                if O in (t[i+1],t[j+1]): e=(t[i+1],t[j+1]); E[e]=E.get(e,0)-w*A[i,j]
    null={abs(h[b[:2]]-h[a[:2]]):x for (a,b),x in E.items() if a[0]==b[0] and a[2]==b[2]}; return null,[abs(x) for (a,b),x in E.items() if not(a[0]==b[0] and a[2]==b[2])],near,len(H)
def folded(phi,h):
    pos=lambda x,k,low:list(P[x[0]])+[h[x[:2]]+(phi[x[2]][x[0]]*k if x[2]==low else 0),Fr(x[2])]
    def vol(q,k): low=min(x[2] for x in q); X=[pos(x,k,low) for x in q]; return det([[a-b for a,b in zip(x,X[0])] for x in X[1:]])
    return sum(vol(q,1)*vol(q,0)<=0 for q in S)
def job(name,phi,h,bump=False):
    print(f'{name}: folded simplices {folded(phi,h)} of {len(S)}',flush=True); L=sum(K[i]*phi[1][i] for i in K); err=[]
    for z,k in ((20,1),(20,2),(30,3)):
        null,oth,near,nh=equations(phi,h,mp.mpf(10)**-z,k,bump); ex={l:Fr(factorial(d))*L/l for l in null}; sg=min((1,-1),key=lambda c:sum(abs(x-c*mp.mpf(ex[l].numerator)/ex[l].denominator) for l,x in null.items()))
        B=max(abs(x-sg*mp.mpf(ex[l].numerator)/ex[l].denominator) for l,x in null.items()); A=max(oth); err.append((A,B))
        print(f'  z 1e-{z}, direction {k}: {nh} hinges, near null with D<0 {near[0]}, D>0 {near[1]}; largest of {len(oth)} other equations {mp.nstr(A,2)}; null edges {[mp.nstr(x,12) for x in null.values()]}, exact {[mp.nstr(sg*mp.mpf(float(ex[l])),12) for l in null]}, largest difference {mp.nstr(B,2)}',flush=True)
    print(f'  error at 1e-20 over error at 1e-30: other equations {mp.nstr(err[0][0]/err[2][0],2)}, null edges {mp.nstr(err[0][1]/err[2][1],2)}',flush=True)
print(f'dimension {n}, seed {seed}: {M} corners, {len(T)} cells at the centre')
jobs={'random':lambda:job('random phi, size 50',f,h1),'solution':lambda:job('phi solves the finite-element equation',[f[0],sol,f[2]],h1),'control':lambda:job('CONTROL phi changed at one vertex of a null line',[f[0],sol,f[2]],h1,True)}
for j in (sys.argv[4:] or jobs): jobs[j]()
