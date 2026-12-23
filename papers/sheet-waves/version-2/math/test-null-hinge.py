"""TEST OF THE NULL HINGE LEMMA, 2026-12-23.  STATEMENT. beta (from the holonomy, regge.py) is a smooth function of the squared lengths through light-like triangles and walls; off them it equals
angle/(16 |area|), one sign for space-like and time-like triangles; S = sum beta D is smooth and dS/ds_e = (1/2) sum beta dD/ds_e there too.
Lengths: a strong wave on the Kuhn grid, g_kappa(e,e) + 2 phi, phi random up to 0.4, at kappa = 1/3 + t, t of both signs. The (1,2,3) triangles inside the sheets x4 = n are light-like at t = 0.
Independent side: dihedral angles, arccos of projected edge vectors, at kappa - i eta, eta = 1e-25, 40 digits; bend = 2 pi - sum.
PREDICTIONS written before the run: (1) |beta_hol - beta_angle| about 1e-20 or less, both signs of t. (2) beta(t) - beta(0) shrinks tenfold when t does, both signs. (3) Regge's own left sides, from angles and areas,
tend to the left sides with beta(0). (4) dS/ds_e agrees with (1/2) sum beta dD to the h^2 of the difference. (5) second and third differences of the left side across t = 0 stay bounded as h shrinks.
REFUTED BY any of these failing. CONTROLS THAT MUST FAIL: (c1) the left side of the light-like edge with its light-like triangles left out ("a null hinge does not contribute") is not the limit from either side;
(c2) one block's angle/(16 area) at a light-like triangle grows without bound as t -> 0 [CORRECTED after the first run, runs/first-n-beta-*.txt: the first wording said
the angle itself, and it stays near 3.4; the first run also counted as light-like the (1,2,3) triangles of the three directions the wave opens; now they are picked by area zero at t = 0]; (c3) dS without the light-like triangles' term.
PRE-RUN BLOCK noise: 1e-40 times (angle size/|t|) plus eta/|t|. null: beta(0)=0 would make (3) and (c1) coincide, so phi is random, not harmonic. independence: angles share only the lengths with regge.py."""
import sys, random, mpmath as mp
from itertools import permutations, product
from regge import *
mp.mp.dps=40; M=mp.mpf; rng=random.Random(5); ph={}
def f(x): return ph.setdefault((x[0]-x[2],x[1]-x[2],x[3]),M(rng.randint(0,4000))/10000)
for a in product(range(-4,5),range(-4,5),range(-2,4)): f((a[0],a[1],0,a[2]))
def L(kap,bump={}):
    def s(X,Y):
        if sum(X)>sum(Y): X,Y=Y,X
        k=sum(Y)-sum(X); v=k-kap*k*k+(2*f(X) if X[3]!=Y[3] else 0); return v+bump.get((X,Y),0)
    return s
def cells(r):
    for x in product((-1,0),repeat=4) if r==1 else product((-1,0,1),repeat=4):
        for o in permutations(range(4)):
            y=list(x); ch=[tuple(y)]
            for i in o: y[i]+=1; ch.append(tuple(y))
            yield tuple(ch)
O=(0,0,0,0)
def angle(t,w1,w2,s):
    o,a,b=t; P=[a,b,w1,w2]; d=[s(o,x) for x in P]; G=[[d[i] if i==j else (d[i]+d[j]-s(P[i],P[j]))/2 for j in range(4)] for i in range(4)]; dt=G[0][0]*G[1][1]-G[0][1]**2
    ip=lambda i,j:G[i][j]-(G[i][0]*(G[1][1]*G[0][j]-G[0][1]*G[1][j])+G[i][1]*(G[0][0]*G[1][j]-G[0][1]*G[0][j]))/dt
    return mp.acos(ip(2,3)/(mp.sqrt(ip(2,2))*mp.sqrt(ip(3,3))))
def beta_angle(t,R,kap):
    s=L(mp.mpc(kap,-mp.mpf(10)**-25)); A=[angle(t,R[k],R[(k+1)%len(R)],s) for k in range(len(R))]; e=2*mp.pi-sum(A); D=heron(s(t[0],t[1]),s(t[0],t[2]),s(t[1],t[2])); return 1j*e/(4*mp.sqrt(D)),A
job=sys.argv[1]; third=M(1)/3
if job=='beta':
    S=list(cells(1)); RG=rings(S); T=[t for t in RG if O in t]; typ=lambda t:tuple(sorted(sum(b)-sum(a) for a,b in zip(sorted(t,key=sum),sorted(t,key=sum)[1:]))); null=[t for t in T if abs(heron(*(L(third)(x,y) for x,y in ((t[0],t[1]),(t[0],t[2]),(t[1],t[2])))))<1e-30]; wall=[t for t in T if t not in null and len({x[3] for x in t})==1]
    print(f'{len(T)} triangles at a corner, light-like at 1/3: {len(null)}'); b0={t:beta(t,RG[t],L(third))[0] for t in T}
    print('light-like triangles at t=0: largest |16 area^2| %s, sizes of beta %s to %s'%(mp.nstr(max(abs(heron(*(L(third)(x,y) for x,y in ((t[0],t[1]),(t[0],t[2]),(t[1],t[2]))))) for t in null),3),mp.nstr(min(abs(b0[t]) for t in null),3),mp.nstr(max(abs(b0[t]) for t in null),3)))
    for k in (int(sys.argv[2]),):
        for sg in(1,-1):
            t_=sg*M(10)**-k; b={t:beta(t,RG[t],L(third+t_))[0] for t in T}; an={t:beta_angle(t,RG[t],third+t_) for t in T}
            dif=max(min(abs(an[t][0]-b[t]),abs(an[t][0]+b[t])) for t in T); sig={int(mp.sign(mp.re(an[t][0])*b[t])) for t in T if abs(b[t])>1e-9}
            print(f't = {sg}e-{k}: beta by holonomy against angle/(16 area), largest difference {mp.nstr(dif,3)}, relative sign {sig}; change of beta from t=0 {mp.nstr(max(abs(b[t]-b0[t]) for t in T),4)}, on the light-like ones {mp.nstr(max(abs(b[t]-b0[t]) for t in null),4)}; c2 one block at a light-like triangle, |angle|/(16 area) {mp.nstr(max(abs(a)/(4*mp.sqrt(abs(heron(*(L(third+t_)(x,y) for x,y in ((t[0],t[1]),(t[0],t[2]),(t[1],t[2]))))))) for t in null for a in an[t][1]),4)}; largest single angle at a space-like triangle in a sheet {mp.nstr(max(abs(a) for t in wall for a in an[t][1]),4)}',flush=True)
            sgn=sig.pop(); E=[(O,q) for q in product((0,1),repeat=4) if q!=O]; row=[]
            for e in E:
                l0=l1=ld=M(0)
                for tr in T:
                    if e[0] in tr and e[1] in tr:
                        x=[v for v in tr if v not in e][0]; c=lambda s:2*(s(e[0],x)+s(e[1],x)-s(*e)); l0+=b0[tr]*c(L(third)); l1+=sgn*mp.re(an[tr][0])*c(L(third+t_)); ld+=(0 if tr in null else b0[tr]*c(L(third)))
                row.append((abs(l1-l0),abs(l1-ld),sum(e[1])==3 and e[1][3]==0,l0))
            print(f'     Regge\'s left sides from angles and areas against beta(0): largest difference over 15 edges {mp.nstr(max(r[0] for r in row),4)}; c1 light-like triangles left out, light-like edge {mp.nstr(max(r[1] for r in row if r[2]),4)}',flush=True)
if job=='action':
    e=(O,{'null':(1,1,1,0),'cross':(1,0,0,1),'long':(1,1,1,1)}[sys.argv[2]]); S=[q for q in cells(2)]; st=[q for q in S if set(e)<=set(q)]; from itertools import combinations as C
    tr={t for q in st for t in C(sorted(q),3)}; near=[q for q in S if any(len(set(q)&set(a))>=3 for a in st)]; RG=rings(near); tr=[t for t in tr if t in RG]; bad=len({t for q in st for t in C(sorted(q),3)})-len(tr)
    def D(t,s): return heron(s(t[0],t[1]),s(t[0],t[2]),s(t[1],t[2]))
    def act(h): s=L(third,{e:h}); return sum(beta(t,RG[t],s)[0]*D(t,s) for t in tr)
    def left(h,dn=False):
        s=L(third,{e:h}); tot=M(0)
        for t in tr:
            if set(e)<=set(t):
                if dn and abs(D(t,L(third)))<1e-30: continue
                x=[v for v in t if v not in e][0]; tot+=beta(t,RG[t],s)[0]*2*(s(e[0],x)+s(e[1],x)-s(*e))
        return tot
    h=M(10)**-5; dS=(act(h)-act(-h))/(2*h); l=left(M(0)); print(f'edge {sys.argv[2]}: {len(tr)} triangles, {bad} missing; dS/ds {mp.nstr(dS,14)}, half the left side {mp.nstr(l/2,14)}, difference {mp.nstr(dS-l/2,3)}; c3 without light-like triangles {mp.nstr(dS-left(M(0),True)/2,4)}')
    for h in(M(10)**-2,M(10)**-3,M(10)**-4): v=[left(k*h) for k in(-2,-1,0,1,2)]; print(f'  h {mp.nstr(h,2)}: second difference {mp.nstr((v[1]-2*v[2]+v[3])/h**2,10)}, third {mp.nstr((v[4]-2*v[3]+2*v[1]-v[0])/(2*h**3),10)}')
