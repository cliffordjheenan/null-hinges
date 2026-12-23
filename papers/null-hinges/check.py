"""Checks the printed formulas of paper.tex. A: Eqs for the hinge responses against the lattice Hessian. B: the one wave, from the printed formulas alone. C: the common speed coefficient in twelve directions. Exact."""
import importlib.util, os, random, sys, io, contextlib
from fractions import Fraction as F
here=os.path.dirname(os.path.abspath(__file__)); sp=importlib.util.spec_from_file_location('ow',os.path.join(here,'code','one-wave.py')); OW=importlib.util.module_from_spec(sp)
with contextlib.redirect_stdout(io.StringIO()): sp.loader.exec_module(OW)
N,W,R,SUB,IX,VEC=OW.N,OW.W,OW.R,OW.SUB,OW.IX,OW.VEC; NS=W.NS; K=F(1,3); pairs=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]; rest=lambda S:tuple(j for j in range(4) if j not in S)
FAC=(1,1,F(-1,2),F(-1,6),F(1,24))   # e^{iq}: orders 1 and 3 carry a factor i
def ser(terms,s0,x,zero):
    """terms (coefficient, S, phase q, 'c' or 'e'): orders 0..4 of sum coeff * cos q or e^{iq} * (s0_S + x_S)"""
    o=[zero]*5
    for w,S,q,t in terms:
        p=None
        for n in range(5):
            p=(zero+1) if n==0 else p*q
            if t=='c' and n%2: continue
            o[n]=o[n]+s0[S]*p*(w*FAC[n])
            if n<3: o[n+2]=o[n+2]+x[S]*p*(w*FAC[n])
    return o
h=F(1,2); srt=lambda *a:tuple(sorted(a))
def bA(i,j,k): a,b=rest((i,j)); q=k[0]+k[1]+k[2]+k[3]; c=F(3,4); return [(c,srt(i,j),q*0,'c'),(c,(a,),(q+k[b])*h,'c'),(c,(b,),(q+k[a])*h,'c'),(-c,srt(a,b),q*h,'c'),(-c,srt(i,j,a),k[a]*h,'c'),(-c,srt(i,j,b),k[b]*h,'c'),(c,(0,1,2,3),(k[a]-k[b])*h,'c')]
def bC(i,k):   # about the centre of the wall T; the hinge centre is k_i/2 away
    T=rest((i,)); c=F(3,4); o=[(c,T,k[0]*0,'c')]
    for l in T: a,b=[z for z in T if z!=l]; o+=[(-c,srt(a,b),k[l]*h,'c'),(c,(l,),(k[a]-k[b])*h,'c')]
    return o
def bD(P,S,k):
    o=[]
    for U in SUB: q=sum((k[z]*(h if z in P else -h) for z in range(4) if z not in U),k[0]*0); o.append((F(3,8)*(-1)**len(U),U,q,'e'))
    return o
A=random.Random(1); ok=True
for t in range(25):
    k=[F(A.randint(-5,5)) for _ in range(4)]; H=[[0]*4 for _ in range(4)]
    for i in range(4):
        for j in range(i,4): H[i][j]=H[j][i]=F(A.randint(-5,5))
    s0={S:sum(H[i][j] for i in S for j in S) for S in SUB}; x={S:F(A.randint(-5,5)) for S in SUB}
    def direct(hh,shift=F(0)):
        c=[F(int(i in hh[0])+int(i in hh[1]),2) for i in range(4)]; T=[(w,SUB[e],sum(k[i]*(sh[i]+F(VEC[e][i],2)-c[i]) for i in range(4))-shift,'e') for (e,sh),w in R[hh].items()]; return ser(T,s0,x,F(0))
    for i in range(4):
        ok&=direct(((i,),rest((i,))),k[i]*h)==ser(bC(i,k),s0,x,F(0))
        for j in range(4):
            if i!=j: ok&=direct(((i,),(j,)))==ser(bA(i,j,k),s0,x,F(0))
    for P,S in pairs: ok&=direct((P,S))==ser(bD(P,S,k),s0,x,F(0))
print('A. printed responses equal the lattice Hessian\'s, orders 0-4, 25 random (k, h, x):',ok)
k,m=OW.k,OW.m; Z=N(0); kS=lambda S,v=k:sum((v[i] for i in S),Z); s0={S:kS(S,m)*kS(S,m) for S in SUB}; x={S:Z for S in SUB}; c=N(0,0,1)
for S in ((0,1,2),(0,2,3)): x[S]=c*F(-3,2)
for S in ((0,1,3),(1,2,3)): x[S]=c*F(3,2)
x[(0,1,2,3)]=(N(1)+c*2)*F(-1,3)
a={srt(i,j):ser(bA(i,j,k),s0,x,Z) for i in range(4) for j in range(i+1,4)}; g={i:ser(bC(i,k),s0,x,Z) for i in range(4)}; d={p:ser(bD(*p,k),s0,x,Z) for p in pairs}
print('B. order 2: class C zero',all(v[2].zero() for v in g.values()),'; D sum zero',sum((v[2] for v in d.values()),Z).zero(),'; A = 2D',all((a[w][2]-d[p][2]*2).zero() for p in pairs for w in p)); print('   D2',[d[p][2] for p in pairs],'\n   A4',{w:v[4] for w,v in a.items()},'\n   C4',[v[4] for v in g.values()],'\n   D4',[v[4] for v in d.values()])
E={}
for i in range(4): E[(i,)]=sum(((a[srt(i,j)][4]-k[j]*k[j]*a[srt(i,j)][2]*F(1,8))*F(4,3) for j in range(4) if j!=i),Z)-g[i][4]*4
for p in pairs:
    for w,o in (p,p[::-1]): E[w]=a[w][4]*F(4,3)-d[p][4]*F(8,3)+kS(o)*kS(o)*d[p][2]*F(1,3)
E[(0,1,2,3)]=sum((v[4] for v in g.values()),Z)*4+sum((v[4] for v in d.values()),Z)*F(16,3)
f=[sum((kS(S)*E[S] for S in list(E) if len(S)<3 and i in S),Z) for i in range(4)]   # sum_{T containing i} k_T E_T = -f_i ; k_T = -k_l for l the missing step
tot=sum(f,Z)*F(1,3); inv={0:N(1),1:N(0,-1),2:N(-1),3:N(0,1)}
for l in range(4): E[rest((l,))]=(tot-f[l])*inv[l]     # k_T E_T = -(tot - f_l), k_T = -k_l
for S in SUB: print('   E',''.join(str(i+1) for i in S).ljust(4),E[S],'   m_S^2',s0[S])
print('   sum over the 15 edges:',sum((E[S]*s0[S] for S in SUB),Z))
# C
T=NS.table(K); Q=NS.Q; P=NS.P; dirs=[(1,2,2),(2,3,6),(1,4,8),(4,4,7),(2,6,9),(6,6,7),(1,2,-2),(0,3,4),(1,0,0),(3,4,12),(2,5,14),(2,10,11)]; good=True
from math import isqrt
Mo=NS.mats(T,[Q(z) for z in P[0]]); hp=NS.add(NS.out(P[1],P[1]),NS.out(P[2],P[2]),-1); al=NS.dot(NS.edges(hp),NS.app(Mo[2],NS.edges(hp)))/NS.ip(K,hp,hp); rows=[]
for v in dirs:
    r=isqrt(sum(z*z for z in v)); n=[F(z,r) for z in v]; e=[F(1),F(0),F(0)] if n!=[1,0,0] else None
    # rational frame: reflection taking the first axis to n
    if e: w=[n[0]-1,n[1],n[2]]; ww=sum(z*z for z in w); fr=[[F(int(i==j))-2*w[i]*w[j]/ww for j in range(3)] for i in range(3)]
    else: fr=[[F(int(i==j)) for j in range(3)] for i in range(3)]
    vec=lambda u:[sum(u[j]*P[j][i] for j in range(3)) for i in range(4)]; ax=[vec([fr[i][j] for i in range(3)]) for j in range(3)]
    kk=[Q(-ax[0][i],F(1,2),K*4-1) for i in range(4)]; M=NS.mats(T,kk); h1=NS.add(NS.out(ax[1],ax[1]),NS.out(ax[2],ax[2]),-1); h2=[[2*z for z in y] for y in NS.out(ax[1],ax[2])]
    c1,c2=[NS.E4(M,y,y)[0]/NS.ip(K,y,y)/al/2 for y in (h1,h2)]; mix=NS.E4(M,h1,h2)[0]; I3=n[0]*n[1]*n[2]; I4=sum(z**4 for z in n)
    want=Q(-(1+I4)/144,-I3/12,F(1,3)); one=(c1==want and c2==want and mix==0); good&=one   # sqrt(1/3) = 1/sqrt 3
    rows.append([1,I3,I4,I3*I3,I3*I4,I4*I4])
    if not one: print('   differs',v,c1,c2,mix,want)
rk=0; A_=[[F(z) for z in r_] for r_ in rows]
for col in range(6):
    p=next((i for i in range(rk,len(A_)) if A_[i][col]!=0),None)
    if p is None: continue
    A_[rk],A_[p]=A_[p],A_[rk]
    for i in range(rk+1,len(A_)): q=A_[i][col]/A_[rk][col]; A_[i]=[y-q*z for y,z in zip(A_[i],A_[rk])]
    rk+=1
print('C. c+ = c- = -(1 + I4)/144 - I3/(12 sqrt 3) in',len(dirs),'directions:',good,'; rank of the six invariants there',rk)
