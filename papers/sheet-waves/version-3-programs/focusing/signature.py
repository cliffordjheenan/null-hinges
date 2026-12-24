"""Proposition 4 (b), (c) of version 3 of the paper: the signature of the area form and its induction step, in exact rational arithmetic.
Separate code from focus.py. Run: python3 signature.py   (standard library only; about a minute)
A corner has edge vectors c_1..c_m, anticlockwise, consecutive angles in (0, pi). f_j = phi(j) - phi(i). K_j = J_j |c_j|.
  F(f) = 1/2 sum_j K_j f_j / |c_j|^2
Marks, written before the first run:
 S1 F has signature (1 positive, 2 zero, m - 3 negative) at every corner, corners with parallel or opposite edges included
 S2 for m >= 4 there is a side whose two neighbours are less than pi apart, measured through that side, unless m = 4 and the edges are two opposite pairs
 S3 for such a side j: F(f) = F(f without j) - K_j^2 / (2 |c_j|^2 (cot d1 + cot d2)) exactly, d1, d2 the angles from c_j to its neighbours, cot d1 + cot d2 > 0
 S4 two opposite pairs: signature (1, 2, 1)
 S5 control: with one consecutive angle above pi the signature is NOT (1, 2, m - 3) at some corner
 S6 C_i = 0: phi = psi solves the corner's equation, F = 0 and phi is not affine (so (b) cannot say "equality only if affine" there)
 S7 Theorem 5 (d): with q = 3/5, sheets Q = diag(q, -q) and then the traceless matrix that makes Sigma isotropic, det M is first zero at exactly 1/q^2"""
from fractions import Fraction as R
import random
random.seed(20261224)
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]; dt=lambda a,b:a[0]*b[0]+a[1]*b[1]
def grads(c,f):
    m=len(c); o=[]
    for k in range(m):
        a,b,x,y=c[k],c[(k+1)%m],f[k],f[(k+1)%m]; d=cr(a,b); o.append(((x*b[1]-y*a[1])/d,(y*a[0]-x*b[0])/d))
    return o
def K(c,f):
    g=grads(c,f); return [cr(c[k],(g[k][0]-g[k-1][0],g[k][1]-g[k-1][1])) for k in range(len(c))]
def F(c,f): k=K(c,f); return sum(k[j]*f[j]/dt(c[j],c[j]) for j in range(len(c)))/2
def polar(c,f,h): return (F(c,[x+y for x,y in zip(f,h)])-F(c,f)-F(c,h))/2
def signature(c):
    m=len(c); E=[[R(int(i==j)) for i in range(m)] for j in range(m)]; A=[[polar(c,x,y) for y in E] for x in E]; p=n=0; idx=list(range(m))
    while idx:
        d=next((i for i in idx if A[i][i]!=0),None)
        if d is None:
            pr=next(((i,j) for i in idx for j in idx if A[i][j]!=0),None)
            if pr is None: break
            i,j=pr
            for k in idx: A[i][k]+=A[j][k]
            for k in idx: A[k][i]+=A[k][j]
            continue
        p+=A[d][d]>0; n+=A[d][d]<0; idx.remove(d)
        for i in idx:
            t=A[i][d]/A[d][d]
            for k in idx: A[i][k]-=t*A[d][k]
    return p,m-p-n,n
half=lambda v:0 if (v[1]>0 or (v[1]==0 and v[0]>0)) else 1
def turn(vs):  # sort by angle, exactly
    import functools
    return sorted(vs,key=functools.cmp_to_key(lambda a,b:(half(a)-half(b)) or (-1 if cr(a,b)>0 else (1 if cr(a,b)<0 else 0))))
def corner(m,big=False):
    while True:
        v=[]
        while len(v)<m:
            w=(R(random.randint(-9,9),random.randint(1,4)),R(random.randint(-9,9),random.randint(1,4)))
            if v and random.random()<.35: s=R(-random.randint(1,5),random.randint(1,4)); w=(s*v[-1][0],s*v[-1][1])
            if w!=(0,0): v.append(w)
        c=turn(v); t=[cr(c[k],c[(k+1)%m]) for k in range(m)]
        if not big and all(x>0 for x in t): return c
        if big and sum(x<0 for x in t)==1 and all(x!=0 for x in t): return c
def less_than_pi(a,b,c):  # angle a->c through b, both parts in (0,pi)
    return cr(a,c)>0
s1=s2=s3=s3n=par=0; N=1500
for _ in range(N):
    m=random.randint(3,9); c=corner(m); f=[R(random.randint(-9,9)) for _ in c]; s1+=signature(c)!=(1,2,m-3)
    opp=[(i,j) for i in range(m) for j in range(i) if cr(c[i],c[j])==0]; par+=bool(opp)
    if m>=4:
        good=[j for j in range(m) if less_than_pi(c[j-1],c[j],c[(j+1)%m])]
        two=m==4 and cr(c[0],c[2])==0 and cr(c[1],c[3])==0
        s2+=(not good)!=two
        for j in good:
            a,b,d=c[j-1],c[j],c[(j+1)%m]; cot=dt(a,b)/cr(a,b)+dt(b,d)/cr(b,d); k=K(c,f)[j]
            s3n+=1; s3+=not(cot>0 and F(c,f)==F(c[:j]+c[j+1:],f[:j]+f[j+1:])-k*k/(2*dt(b,b)*cot))
print(N,"corners, 3 to 9 neighbours,",par,"with a pair of opposite edges")
print("S1 signature wrong at",s1); print("S2 wrong at",s2); print("S3 identity wrong in",s3,"of",s3n)
s4=0
for _ in range(200):
    while True:
        a,b=[(R(random.randint(-9,9)),R(random.randint(-9,9))) for _ in range(2)]
        if cr(a,b)>0: break
    x,y=R(random.randint(1,9),random.randint(1,9)),R(random.randint(1,9),random.randint(1,9)); s4+=signature([a,b,(-x*a[0],-x*a[1]),(-y*b[0],-y*b[1])])!=(1,2,1)
print("S4 wrong at",s4,"of 200")
print("S5 control, an angle above pi: signature differs at",sum(signature(c)!=(1,2,len(c)-3) for c in (corner(random.randint(4,7),True) for _ in range(300))),"of 300")
# S6: c = (1,0),(0,1),(-1,0),(0,-t): C is linear-fractional in the lengths; search small rational corners for C = 0
hit=None
for _ in range(200000):
    m=random.choice((4,5)); c=[(R(random.randint(-4,4)),R(random.randint(-4,4))) for _ in range(m)]
    if (0,0) in c: continue
    c=turn(c)
    if all(cr(c[k],c[(k+1)%m])>0 for k in range(m)):
        psi=[dt(v,v) for v in c]
        if F(c,psi)==0: hit=c; break
if hit:
    psi=[dt(v,v) for v in hit]; g=grads(hit,psi); print("S6 corner",[tuple(map(str,v)) for v in hit],"equation:",sum(K(hit,psi)),"F:",F(hit,psi),"affine:",len(set(g))==1)
else: print("S6 no corner with C = 0 found")
q=R(3,5); S=[q/(1+q),-q/(1-q)]; M=[1+q,1-q]; lam=(S[0]+S[1])/2; P=[lam*x for x in M]; print("S7 second sheet",[str(lam-x) for x in S],"trace",2*lam-S[0]-S[1],"zero of M at",[str(1-M[i]/P[i]) for i in (0,1)],"bound",1/q**2)
