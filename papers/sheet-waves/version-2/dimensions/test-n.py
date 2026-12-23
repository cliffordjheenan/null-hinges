"""TEST OF THE SHEET THEOREM IN n DIMENSIONS, 2026-12-23.  d = n - 2; a net in d-space: the star of one interior corner 0, from the convex hull of random directions with random radii (irregular, corners of different degree).
DERIVED BEFORE THE RUN (sheet-theorem-n.md): (A) every equation but those of the light-like edges is exactly 0 for every phi; (B) the light-like edge over 0 of step l has left side = (one sign) (d!/l) sum_j K_0j phi_j,
K the stiffness matrix of linear finite elements, computed here from the corners alone; (C) n = 3: only affine phi solve it. Heights along the lines are arbitrary; corners differ from sheet to sheet in job "moved".
AFTER THE FIRST RUN (runs/n*.txt): job "moved" failed for n = 5, seed 1 only. HYPOTHESIS, written before the next run: that random move folds a block of the slab over (the sign of its determinant changes), which the hypothesis that the
slabs are triangulated excludes; no screen for it was in the test. PREDICTION (mode "fold", same random numbers): folded blocks > 0 for n = 5 seed 1, and 0 for n = 3, n = 4 and n = 5 seeds 2, 3; seed 1 with a move that folds nothing: all exact.
If seed 1 has no folded block, or still fails without one, the theorem as worded is refuted for corners that change from sheet to sheet.
REFUTED BY one inexact zero in (A), or a ratio in (B) that is not exactly +1 throughout (or -1 throughout) for a given n.
CONTROLS THAT MUST FAIL: phi(0) = plain mean of the neighbours (light-like edge not zero); phi changed at one vertex of a light-like line (others not zero); a sheet simplex with no light-like edge (others not zero), and with phi affine on it (others zero again).
PRE-RUN BLOCK noise: none, exact fractions (floats appear only on failure). null: random phi gives nonzero (B). independence: regge_n.py has lengths only. inference: any failure kills the clause as worded."""
import random; from regge_n import *; from itertools import permutations
from math import factorial
def hull(D,d):
    F=[]
    for t in C(range(len(D)),d):
        M=[[D[t[i]][k]-D[t[0]][k] for k in range(d)] for i in range(1,d)]; sg={det([[x[k]-D[t[0]][k] for k in range(d)]]+M)>0 for j,x in enumerate(D) if j not in t and det([[x[k]-D[t[0]][k] for k in range(d)]]+M)!=0}
        o=det([[-D[t[0]][k] for k in range(d)]]+M)
        if len(sg)==1 and o!=0 and (o>0)==next(iter(sg)): F.append(t)
    return F
def net(d,N,rng):
    if d==1: return [(Fr(0),),(Fr(7,10),),(Fr(-13,10),)],[(0,1),(0,2)]
    while True:
        D=[]
        for _ in range(N): v=[rng.gauss(0,1) for _ in range(d)]; r=math.sqrt(sum(x*x for x in v)); D.append(tuple(Fr(round(100*x/r),100) for x in v))
        F=hull(D,d); fc={}
        for t in F:
            for r in C(t,d-1): fc[r]=fc.get(r,0)+1
        if F and all(v==2 for v in fc.values()) and {x for t in F for x in t}==set(range(N)):
            P=[tuple([Fr(0)]*d)]+[tuple(x*r for x in v) for v in D for r in [Fr(rng.randint(70,150),100)]]; return P,[(0,)+tuple(x+1 for x in t) for t in F]
def lam(P,t):
    d=len(t)-1; A=[[P[t[i]][k]-P[t[0]][k] for k in range(d)] for i in range(1,d+1)]; I,D=inv(A); g=[[I[k][i] for k in range(d)] for i in range(d)]; return [[-sum(r[k] for r in g) for k in range(d)]]+g,abs(D)/factorial(d)
def stiff(P,T,f):
    tot=Fr(0)
    for t in T:
        if 0 in t: g,V=lam(P,t); a=[sum(f[t[i]]*g[i][k] for i in range(len(t))) for k in range(len(P[0]))]; tot+=V*sum(x*y for x,y in zip(a,g[t.index(0)]))
    return tot
def columns(T,ms): return [tuple([(t[i],m) for i in range(j+1)]+[(t[i],m+1) for i in range(j,len(t))]) for t in map(sorted,T) for m in ms for j in range(len(t))]
def slabs(K): return [tuple([(*v,n) for v in q[:j+1]]+[(*v,n+1) for v in q[j:]]) for q in map(sorted,K) for n in(0,1) for j in range(len(q))]
def go(name,P,K,T,phi,rng,step=None,bump=False,h=None):
    M=len(P[1]); h=h or {(i,m):Fr(3*m)+Fr(rng.randint(0,200),100) for i in range(M) for m in range(-2,3)}
    def s(X,Y):
        if X[2]>Y[2]: X,Y=Y,X
        d=sum((a-b)**2 for a,b in zip(P[X[2]][X[0]],P[Y[2]][Y[0]]))
        return d if X[2]==Y[2] else d-2*(h[Y[:2]]-h[X[:2]]-phi[X[2]][X[0]]-(Fr(1,10) if bump and X==(0,0,1) else 0))
    if FOLD:
        X=lambda P,q:[(*P[y[2]][y[0]],Fr(y[2]),h[y[:2]]) for y in q]; o=lambda P,q:(lambda V:det([[V[i][k]-V[0][k] for k in range(len(V)-1)] for i in range(1,len(V))]))(X(P,q)); B=[q for q in slabs(K) if (0,0,1) in q]; w=sum(o(P,q)*o(same,q)<=0 for q in B)
        if 'moved' not in name: return
        print(f'{name}: folded blocks at the centre {w} of {len(B)}')
        if 'redrawn' not in name and w==0: return
    try: E,nh=at_vertex(slabs(K),(0,0,1),s)
    except AssertionError as x: print(name,'STOPPED',x); return
    null=[e for e in E if e[0][0]==e[1][0] and e[0][2]==e[1][2]]; oth=[x for e,x in E.items() if e not in null]; bad=[abs(float(x)) for x in oth if x!=0]; d=len(P[1][0]); r=[]
    for e in null:
        l=abs(h[e[1][:2]]-h[e[0][:2]]); L=stiff(P[1],T[0] if min(e[0][1],e[1][1])<0 else T[1],phi[1]); r.append(str(Fr(E[e])*l/(factorial(d)*L)) if L!=0 else f'equation {"0" if E[e]==0 else float(E[e])}, Laplacian 0')
    print(f'{name}: {nh} hinges; other equations {len(oth)}, not exactly zero {len(bad)}{" (largest %.1e)"%max(bad) if bad else ""}; light-like edges {["%.3g"%float(E[e]) for e in null]}, against (d!/l) x Laplacian: {r}',flush=True)
FOLD=sys.argv[-1]=='fold'; n,N,seed=map(int,sys.argv[1:4]); d=n-2; rng=random.Random(seed); P,T=net(d,N,rng); same=[P]*3; R=lambda z:{i:Fr(rng.randint(-1000,1000),1000)*z for i in range(len(P)+1)}; K=columns(T,(-1,0)); TT=(T,T)
print(f'n = {n}, seed {seed}: {len(P)} corners, {len(T)} cells at the centre, {len(slabs(K))} simplices')
f=[R(50),R(50),R(50)]; go('random phi, size 50',same,K,TT,f,rng)
def solve(g,plain=False):
    g=dict(g); g[0]=Fr(0); 
    if plain: nb={x for t in T for x in t}-{0}; g[0]=sum(g[x] for x in nb)/len(nb); return g
    one={i:Fr(int(i==0)) for i in g}; g[0]=-stiff(P,T,g)/stiff(P,T,one); return g
go('phi solves the finite-element equation',same,K,TT,[f[0],solve(f[1]),f[2]],rng)
if len(sys.argv)<5 or FOLD:
    Q=[[tuple(x+Fr(rng.randint(-4,4),100) for x in p) for p in P] for _ in range(3)]; go('corners moved from sheet to sheet, random phi',Q,K,TT,f,rng)
    if FOLD:
        if n==5 and seed==1:
            for z in (2,1,Fr(1,2)): Q=[[tuple(x+Fr(rng.randint(-4,4),100)*z/2 for x in p) for p in P] for _ in range(3)]; go(f'corners moved, redrawn at size {float(z)*2:.0f} per cent',Q,K,TT,f,rng)
        sys.exit()
    if n>3: go('CONTROL plain mean',same,K,TT,[f[0],solve(f[1],True),f[2]],rng)
    go('CONTROL phi changed at one vertex of the line',same,K,TT,[f[0],solve(f[1]),f[2]],rng,bump=True)
    if n>3:
        t=T[0]; b=len(P); cn=tuple(sum(P[x][k] for x in t[1:])/d*Fr(13,10) for k in range(d)); P2=P+[cn]; T1=T+[tuple(t[1:])+(b,)]; U=[x for x in T if x!=t]+[(0,b)+r for r in C(t[1:],d-1)]; hh={(i,m):Fr(4*m)+(2 if i in(0,b) else 0)+Fr(rng.randint(0,50),100) for i in range(b+1) for m in range(-2,3)}
        K2=columns(T1,(-1,))+[tuple((x,0) for x in sorted(t+(b,)))]+columns(U,(0,)); g=[{i:x/500 for i,x in f[k].items()} for k in range(3)]
        for i in range(b+1): 
            for k in range(3): g[k].setdefault(i,Fr(rng.randint(-100,100),1000))
        go('CONTROL sheet simplex with no light-like edge',[P2]*3,K2,(T1,U),g,rng,h=hh)
        a=dict(g[1]); 
        for x in t+(b,): a[x]=sum(P2[x][k]*Fr(k+1,17) for k in range(d))+Fr(1,30)
        go('   the same, phi affine on that simplex',[P2]*3,K2,(T1,U),[g[0],a,g[2]],rng,h=hh)
