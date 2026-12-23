"""THIRD TEST OF THE SHEET THEOREM, 2026-12-23: arbitrary heights along the light-like lines, and a sheet block (tetrahedron) WITHOUT a light-like edge.
DERIVED BY HAND BEFORE THE RUN. (H) The heights of the vertices along each light-like line may be any increasing numbers: (A) and (B) of test-sheets.py unchanged.
(Q) Let one tetrahedron of sheet 1 have corners over a convex plane quadrilateral ABCD (diagonal AC below, BD above) and no light-like edge. With sum l_i = 0, sum l_i p_i = 0, the shift phi scales the light-like
direction of that tetrahedron by r = 1 + (sum l_i phi_i)/(sum l_i v_i), so its four faces, which are space-like, bend by +-log r. As dA/ds = cot(opposite angle)/4, the left sides are
AC: +-(1/2) log r (cot B + cot D);  AB: +-(1/2) log r (cot ACB - cot ADB).  All vanish if and only if r = 1 (phi affine on ABCD) or A, B, C, D lie on one circle.
PREDICTIONS: generic quadrilateral, generic phi: the equations of AC and AB fail with those values; phi affine on ABCD: they hold; corners on a circle: they hold for generic phi, r not 1.
REFUTED BY a ratio other than 1/2 in size, or a failure on the circle.  CONTROL: the circle case with one corner moved off the circle must fail.
CORRECTION after the first run (runs/first-s3.txt), written before the second: (H) said the constant 1/2 is unchanged. It is not: the ratio ran from 0.156 to 0.184 with spacings near 3. The holonomy fixes
beta times the edge vectors, U^V with V the light-like edge, so beta goes as 1/spacing. NEW PREDICTION: left side = (1/(2 l)) x cotangent sum, l = the step of v along that edge; so left side x l / sum = 1/2 as an exact fraction.
This changes no solution: l is a common factor of the whole equation. REFUTED BY any value other than the fraction 1/2.
PRE-RUN BLOCK noise: about 1e-16 (floats enter through log r only); null: 0; criterion: ratio 1/2 to 1e-12, zeros below 1e-14; independence: regge.py has lengths only."""
import random, sys, math
import importlib.util
sp=importlib.util.spec_from_file_location('ts','test-sheets.py'); ts=importlib.util.module_from_spec(sp); sp.loader.exec_module(ts)
from regge import *
rng=random.Random(11)
def run(name,quad,affine=False,flip=True):
    P=[*quad,(Fr(3),Fr(0)),(Fr(1,5),Fr(3)),(Fr(-3),Fr(1,7)),(Fr(0),Fr(-3))]; ann=[]
    for a in range(4): b=(a+1)%4; ann+=[(a,b,4+a),(b,4+a,4+b)]
    T=[(0,1,2),(0,2,3)]+ann; U=[(0,1,3),(1,2,3)]+ann if flip else T
    col=lambda T,ms:[tuple([(t[i],m) for i in range(j+1)]+[(t[i],m+1) for i in range(j,3)]) for t in map(sorted,T) for m in ms for j in range(3)]
    K=col(T,(-2,-1))+([tuple((i,0) for i in range(4))] if flip else [])+col(U,(0,1)); K=[tuple(sorted(t)) for t in K]
    S=[tuple([(*v,n) for v in t[:j+1]]+[(*v,n+1) for v in t[j:]]) for t in K for n in(0,1) for j in range(4)]
    h={(i,m):Fr(3*m)+(1 if i in(1,3) else 0)+Fr(rng.randint(0,100),300) for i in range(8) for m in range(-2,3)}
    f=[{i:Fr(rng.randint(-100,100),1000) for i in range(8)} for _ in range(3)]
    if affine:
        for i in range(4): f[1][i]=P[i][0]/7-P[i][1]/9+Fr(1,50)
    def s(X,Y):
        if X[2]>Y[2]: X,Y=Y,X
        p,q=P[X[0]],P[Y[0]]; d=(p[0]-q[0])**2+(p[1]-q[1])**2; return d if X[2]==Y[2] else d-2*(h[Y[:2]]-h[X[:2]]-f[X[2]][X[0]])
    inn=[(i,0,1) for i in range(4)]; E={tuple(sorted((a,b))) for q in S for a in q for b in q if a<b and a[0]<4 and b[0]<4 and (a in inn or b in inn)}
    R,_=equations(S,s,E); R={e:x for e,x in R.items() if x is not None}; null=[e for e in R if e[0][0]==e[1][0] and e[0][2]==e[1][2]]; oth={e:float(x) for e,x in R.items() if e not in null}
    rat=[]
    for e in null:
        L=ts.lap(P,T if min(e[0][1],e[1][1])<0 else U,f[1],e[0][0])[0]; rat.append(R[e]/L*abs(h[e[1][:2]]-h[e[0][:2]]))
    print(f'{name}: other equations {len(oth)}, largest {max(map(abs,oth.values())):.1e}, above 1e-14: {sum(abs(x)>1e-14 for x in oth.values())}; light-like edges {len(null)}, (left side) x (spacing) / (cotangent sum of the net on their own side): {sorted({str(x) for x in rat})}')
    if flip:
        X=[[P[i][0] for i in range(4)],[P[i][1] for i in range(4)],[Fr(1)]*4]; mi=lambda c:(lambda M:M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))([[r[j] for j in range(4) if j!=c] for r in X])
        l=[(-1)**c*mi(c) for c in range(4)]; r=1+sum(l[i]*f[1][i] for i in range(4))/sum(l[i]*h[(i,0)] for i in range(4)); g=lambda a,b:oth[((a,0,1),(b,0,1))]
        ca=ts.cot(P[0],P[2],P[1])+ts.cot(P[0],P[2],P[3]); cb=ts.cot(P[0],P[1],P[2])-ts.cot(P[0],P[1],P[3]); lr=math.log(r)
        print(f'    r = {float(r):.6f}; edge AC {g(0,2):.6e}, edge AB {g(0,1):.6e}; ratios to log r times the cotangents', [f'{x/(lr*float(c)):.12f}' if r!=1 and c else 'both zero' if abs(x)<1e-14 else 'FAIL' for x,c in((g(0,2),ca),(g(0,1),cb))],flush=True)
gen=[(Fr(1),Fr(0)),(Fr(1,6),Fr(11,10)),(Fr(-9,10),Fr(1,5)),(Fr(-1,10),Fr(-7,10))]; cir=[(Fr(1),Fr(0)),(Fr(3,5),Fr(4,5)),(Fr(-4,5),Fr(3,5)),(Fr(-5,13),Fr(-12,13))]
run('(H) arbitrary heights, no such block',gen,flip=False); run('(Q) generic quadrilateral, generic phi',gen); run('(Q) generic quadrilateral, phi affine on it',gen,affine=True); run('(Q) corners on a circle, generic phi',cir)
run('CONTROL one corner off the circle',[(Fr(11,10),Fr(0))]+cir[1:])
