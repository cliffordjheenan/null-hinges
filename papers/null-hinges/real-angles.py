"""Is the rational Hessian the second variation of Regge's action with REAL Lorentzian angles? One simplex, Kuhn cut, kappa in (1/4, 1/2) on both sides of 1/3 and above 1/2.
At hinge t opposite vertices i, j the normal plane is spacelike (rotation angle) for a timelike hinge, Lorentzian (boost) for a spacelike one. Angle from the simplex's inverse Gram table g: C = -g_ij/root|g_ii g_jj|.
Compared: real area x numerical derivative of the real angle, against the table T of shake-grid times one factor for the whole simplex, up to a sign for each hinge. The sign is then tested by Schlaefli: sum of sign x area x d(angle) = 0."""
import importlib.util, os, math, random
from fractions import Fraction as F
from itertools import combinations
here=os.path.dirname(os.path.abspath(__file__)); sp=importlib.util.spec_from_file_location('g',os.path.join(here,'code','shake-grid.py')); G=importlib.util.module_from_spec(sp); sp.loader.exec_module(G)
E=list(combinations(range(5),2))
def gram(s):
    W=[[(s[0][a]+s[0][b]-s[a][b])/2 for b in range(1,5)] for a in range(1,5)]; K=G.inv(W); g=[[0.]*5 for _ in range(5)]
    for a in range(4):
        for b in range(4): g[a+1][b+1]=K[a][b]
    for a in range(1,5): g[a][0]=g[0][a]=-sum(g[a][1:])
    g[0][0]=-sum(g[0][1:]); return g
def angle(s,ij):
    g=gram(s); i,j=ij; p=g[i][i]*g[j][j]; C=-g[i][j]/math.sqrt(abs(p)); D=p-g[i][j]**2
    if D>0: return 'rotation',math.acos(C)
    return ('boost, like normals' if p>0 else 'boost, unlike normals'),(math.copysign(math.acosh(abs(C)),C) if p>0 else math.asinh(C))
def area2(s,ij):
    a,b,c=[v for v in range(5) if v not in ij]; p,q,r=s[a][b],s[b][c],s[a][c]; return (2*(p*q+q*r+p*r)-p*p-q*q-r*r)/16
def flat(kap): return [[abs(i-j)-kap*(i-j)**2 for j in range(5)] for i in range(5)]
nst=lambda ij:tuple(sorted((lambda v:(v[1]-v[0],v[2]-v[1]))([v for v in range(5) if v not in ij])))
for kap in (0.28,0.31,0.36,0.42,0.47,0.6,1.3):
    s0=flat(kap); T=G.block(F(kap).limit_denominator(1000)*4); h=1e-5; rows={}; kinds={}
    for ij in E:
        A=math.sqrt(abs(area2(s0,ij))); k0,_=angle(s0,ij); kinds.setdefault((nst(ij),k0),0); kinds[nst(ij),k0]+=1; rows[ij]=[]
        for e in E:
            v=[]
            for sg in (1,-1):
                s=[r[:] for r in s0]; s[e[0]][e[1]]+=sg*h; s[e[1]][e[0]]+=sg*h; v.append(angle(s,ij)[1])
            rows[ij].append(A*(v[0]-v[1])/(2*h))
    # T rows are derivative-of-area x angle sums by edge; rebuild 'area x d angle' for each hinge from the same formula
    g=gram(s0); sign={}; fac=set(); worst=0
    for ij in E:
        i,j=ij; D=g[i][i]*g[j][j]-g[i][j]**2; dG=lambda p,q,e:(g[p][e[0]]*g[e[1]][q]+g[p][e[1]]*g[e[0]][q])/2
        rat=[area2(s0,ij)*0+(dG(i,j,f)-g[i][j]/2*(dG(i,i,f)/g[i][i]+dG(j,j,f)/g[j][j])) for f in E]   # numerator N; A x dtheta = const x N (area^2 is prop. to D)
        m=max(range(10),key=lambda n:abs(rat[n])); r=rows[ij][m]/rat[m]; sign[ij]=math.copysign(1,r); fac.add(round(abs(r),5)); worst=max(worst,max(abs(rows[ij][n]-r*rat[n]) for n in range(10)))
    # whole table: sum over hinges of sign x dA/ds_e x d(angle)/ds_f, sign = -1 on spacelike hinges, against T, one factor
    sgn={ij:(-1 if area2(s0,ij)>0 else 1) for ij in E}; rule=all(sgn[ij]==sign[ij] for ij in E); H={}
    for ij in E:
        A=math.sqrt(abs(area2(s0,ij)))
        for ne,e in enumerate(E):
            v=[]
            for q in (1,-1):
                s=[r[:] for r in s0]; s[e[0]][e[1]]+=q*h; s[e[1]][e[0]]+=q*h; v.append(math.sqrt(abs(area2(s,ij))))
            dA=(v[0]-v[1])/(2*h)
            for nf,f in enumerate(E): H[e,f]=H.get((e,f),0)+sgn[ij]*dA*rows[ij][nf]/A
    big=max(T,key=lambda q:abs(T[q])); ratio=H[big]/float(T[big]); full=max(abs(H[q]-ratio*float(T.get(q,0))) for q in H)/max(abs(v) for v in H.values())
    sch=max(abs(sum(sign[ij]*rows[ij][n] for ij in E)) for n in range(10)); plain=max(abs(sum(rows[ij][n] for ij in E)) for n in range(10))
    print('kappa',kap,'| WHOLE TABLE equals T times',round(ratio,5),'root(4k-1)=',round(math.sqrt(4*kap-1),5),'relative misfit',f'{full:.0e}','| sign -1 exactly on spacelike hinges',rule,'| one factor for all hinges:',len(fac)==1,sorted(fac)[:4],' worst misfit',f'{worst:.0e}','| Schlaefli with signs',f'{sch:.0e}',' without',f'{plain:.0e}','| signs by kind',{(nst(ij),angle(s0,ij)[0]):int(sign[ij]) for ij in E})
