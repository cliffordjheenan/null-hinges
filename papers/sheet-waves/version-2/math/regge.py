"""Regge's equations on ANY four-dimensional triangulation, from squared edge lengths only. Works in exact fractions, floats or mpmath numbers. Shares no code with papers/sheet-waves/blocks.py.

Round a triangle with edge vectors U, V the simplices have the further corners w_k, w_(k+1). In simplex k use the basis (w_k, w_(k+1), U, V) with Gram matrix G_k. To pass the wall (w_(k+1), U, V):
first the linear chart C: w_k -> -w_(k+2), wall fixed; then the isometry T = 1 + y n, n the coordinate that vanishes on the wall. With g = metric carried by C from simplex k, h = G_(k+1),
g - h = n q + q n; mu = sqrt(det g/det h) > 0; c = h^-1(q,q)/(1 + h^-1(n,q) + mu); y = h^-1 q - c h^-1 n.   No division by h^-1(n,n), so light-like walls are allowed.
beta: ((H - H^-1)/2 lowered)(w_1, w_2)/(8 sqrt|det G_1|) = beta*sinh(z)/z, z^2 = 16 beta^2 D, D = 16 area^2 (positive for a space-like triangle). beta = angle/(16 |area|) off the null case.
Equation of the edge e: sum over triangles of beta dD/ds_e."""
from fractions import Fraction as Fr
from math import isqrt
import math
def inv(A):
    n=len(A); M=[list(r)+[type(A[0][0])(int(i==j)) if not isinstance(A[0][0],int) else Fr(int(i==j)) for j in range(n)] for i,r in enumerate(A)]; det=1
    for c in range(n):
        p=max(range(c,n),key=lambda r:abs(M[r][c])); 
        if M[p][c]==0: raise ZeroDivisionError('degenerate simplex')
        if p!=c: M[c],M[p]=M[p],M[c]; det=-det
        det=det*M[c][c]; q=M[c][c]; M[c]=[x/q for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0: f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [r[n:] for r in M],det
mul=lambda A,B:[[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def root(x):
    if isinstance(x,Fr):
        a,b=isqrt(x.numerator) if x>=0 else -1,isqrt(x.denominator)
        if a>=0 and a*a==x.numerator and b*b==x.denominator: return Fr(a,b)
        raise ArithmeticError('irrational volume ratio')
    if hasattr(x,'ae'): import mpmath; return mpmath.sqrt(x)
    return math.sqrt(x)
def rings(simps):
    """triangle -> closed list w_1, w_2, ... of further corners (only where the ring closes)"""
    H={}
    from itertools import combinations as C
    for s in simps:
        for t in C(sorted(s),3): H.setdefault(t,[]).append(tuple(x for x in s if x not in t))
    out={}
    for t,E in H.items():
        nb={}
        for a,b in E: nb.setdefault(a,[]).append(b); nb.setdefault(b,[]).append(a)
        if any(len(v)!=2 for v in nb.values()): continue
        st=E[0][0]; R=[st,nb[st][0]]
        while True:
            x=[y for y in nb[R[-1]] if y!=R[-2]][0] if nb[R[-1]][0]!=nb[R[-1]][1] else R[-2]
            if x==st: break
            R.append(x)
        if len(R)==len(E): out[t]=R
    return out
def heron(p,q,r): return 2*p*q+2*q*r+2*r*p-p*p-q*q-r*r
def beta(t,R,s):
    o,a,b=t; L=lambda x,y:s(x,y)
    def G(w1,w2):
        P=[w1,w2,a,b]; d=[L(o,x) for x in P]; return [[d[i] if i==j else (d[i]+d[j]-L(P[i],P[j]))/2 for j in range(4)] for i in range(4)]
    N=len(R); Gs=[G(R[k],R[(k+1)%N]) for k in range(N)]; H=None; dets=[]; invs=[]
    for g in Gs: i,d=inv(g); invs.append(i); dets.append(d); assert d<0,'not Lorentzian'
    z=type(Gs[0][0][0])(0); one=type(Gs[0][0][0])(1)
    for k in range(N):
        g0=Gs[k]; h=Gs[(k+1)%N]; hi=invs[(k+1)%N]
        # C in coordinates: (x0,x1,x2,x3) of basis k -> basis k+1 (w_(k+1), w_(k+2), U, V): (x1,-x0,x2,x3); carried metric g
        idx=[1,0,2,3]; sg=[1,-1,1,1]   # basis vector j of simplex k+1 = sg*basis vector idx[j] of simplex k
        g=[[sg[i]*sg[j]*g0[idx[i]][idx[j]] for j in range(4)] for i in range(4)]
        D=[[g[i][j]-h[i][j] for j in range(4)] for i in range(4)]; q=[D[1][j] for j in range(4)]; q[1]=q[1]/2   # n = coordinate 1
        hq=[sum(hi[i][j]*q[j] for j in range(4)) for i in range(4)]; hn=[hi[i][1] for i in range(4)]
        mu=root(dets[k]/dets[(k+1)%N]); den=1+hq[1]+mu
        qq=sum(x*y for x,y in zip(q,hq)); c=qq/den; y=[u-c*v for u,v in zip(hq,hn)]
        T=[[(one if i==j else z)+(y[i] if j==1 else z) for j in range(4)] for i in range(4)]
        Cm=[[z,one,z,z],[-one,z,z,z],[z,z,one,z],[z,z,z,one]]; S=mul(T,Cm); H=S if H is None else mul(S,H)
    A=[[(x-y)/2 for x,y in zip(r1,r2)] for r1,r2 in zip(H,inv(H)[0])]; w=mul(Gs[0],A)[0][1]
    Dd=heron(L(o,a),L(o,b),L(a,b)); exact=isinstance(w,Fr)
    if exact and w==0: return Fr(0),H
    vol=root(-dets[0]) if not exact else None
    if exact:
        try: vol=root(-dets[0])
        except ArithmeticError: vol=math.sqrt(-dets[0]); w=float(w)
    m=w/(8*vol)
    if Dd==0: return m,H
    x=16*m*m*Dd
    if not exact and hasattr(x,'ae'):
        import mpmath; r=mpmath.sqrt(mpmath.mpc(x)); f=mpmath.asinh(r)/r if abs(r)>mpmath.mpf(10)**-12 else 1-x/6; return m*mpmath.re(f),H
    x=float(x); r=math.sqrt(abs(x)); f=1-x/6+3*x*x/40 if r<1e-3 else (math.asinh(r)/r if x>0 else math.asin(r)/r); return float(m)*f,H
def equations(simps,s,edges,RG=None,drop_null=False):
    """left sides for the edges whose triangles are all interior; None otherwise"""
    from itertools import combinations as C
    RG=RG or rings(simps); T={}
    for q in simps:
        for t in C(sorted(q),3):
            for e in C(t,2): T.setdefault(e,set()).add(t)
    out={}; B={}
    for e in edges:
        e=tuple(sorted(e)); tot=0
        if any(t not in RG for t in T[e]): out[e]=None; continue
        for t in T[e]:
            if t not in B: B[t]=beta(t,RG[t],s)[0]
            x=[v for v in t if v not in e][0]; se=s(*e); p,q=s(e[0],x),s(e[1],x)
            if drop_null and heron(se,p,q)==0: continue
            tot=tot+B[t]*2*(p+q-se)
        out[e]=tot
    return out,B
