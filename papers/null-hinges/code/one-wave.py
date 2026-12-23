"""One wave decides: E(mm,mm) = (number) x (one fixed form), the form not zero along a face axis. Wave: k = (1,i,-1,-i), m = (1,c,1,c), c^2 = -4c-1 (light-like, square, in one light plane at kappa = 1/3).
Settled lengths by hand formula: zero for one- and two-step edges; three steps: x_T = -G_T/4, G_T = sum over l in T of (m_l^2 k_i k_j + m_i m_j k_l^2); four steps from S = 0."""
import importlib.util, os
from fractions import Fraction as F
here=os.path.dirname(os.path.abspath(__file__)); sp=importlib.util.spec_from_file_location('w5',os.path.join(here,'why-third-5.py')); W=importlib.util.module_from_spec(sp); sp.loader.exec_module(W)
K=F(1,3); TR,SUB,IX,VEC,cl,L=W.TR,W.SUB,W.IX,W.VEC,W.cl,W.L; R={h:{k:(w.a if hasattr(w,'a') else w) for k,w in v.items()} for h,v in W.rules(K).items()}
class N:                                   # p + q i + r c + s ic
    def __init__(z,*v): z.v=tuple(F(x) for x in v)+(F(0),)*(4-len(v))
    def __add__(a,b): b=b if isinstance(b,N) else N(b); return N(*[x+y for x,y in zip(a.v,b.v)])
    __radd__=__add__
    def __neg__(a): return N(*[-x for x in a.v])
    def __sub__(a,b): return a+(-b if isinstance(b,N) else N(-b))
    def __mul__(a,b):
        if not isinstance(b,N): return N(*[x*b for x in a.v])
        cm=lambda x,y:(x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]); A,B,C,D=a.v[:2],a.v[2:],b.v[:2],b.v[2:]; p,q,r=cm(A,C),tuple(x+y for x,y in zip(cm(A,D),cm(B,C))),cm(B,D)
        return N(p[0]-r[0],p[1]-r[1],q[0]-4*r[0],q[1]-4*r[1])
    __rmul__=__mul__
    def zero(a): return not any(a.v)
    def __repr__(a): return ' '.join(f'{x}{n}' for x,n in zip(a.v,('','i','c','ic')) if x) or '0'
k=[N(1),N(0,1),N(-1),N(0,-1)]; m=[N(1),N(0,0,1),N(1),N(0,0,1)]; su=lambda v,S:sum((v[i] for i in S),N(0)); e2=lambda a,b:sum((a[i]*b[j] for i in range(4) for j in range(4) if i!=j),N(0))
print('light-like and square:',e2(k,k),e2(k,m),e2(m,m)); s0=[su(m,S)*su(m,S) for S in SUB]; x=[N(0)]*15
for T in SUB:
    if len(T)==3: x[IX[T]]=sum((m[l]*m[l]*k[i]*k[j]+m[i]*m[j]*k[l]*k[l] for l in T for i,j in [[z for z in T if z!=l]]),N(0))*F(-1,4)
def orders(h,x):
    c=[F(int(i in h[0])+int(i in h[1]),2) for i in range(4)]; o=[N(0)]*5
    for (e,sh),w in R[h].items():
        q=sum((k[i]*(sh[i]+F(VEC[e][i],2)-c[i]) for i in range(4)),N(0)); p=N(1)
        for n,f in enumerate((1,1,F(-1,2),F(-1,6),F(1,24))):
            o[n]=o[n]+s0[e]*p*(w*f)
            if n<3: o[n+2]=o[n+2]+x[e]*p*(w*f)
            p=p*q
    return o
pairs=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]; S0=sum((orders(p,x)[2] for p in pairs),N(0)); w=sum(R[p].get((14,(0,0,0,0)),0) for p in pairs); x[14]=S0*(F(-1)/w)
O={h:orders(h,x) for h in TR}; print('settled lengths: triples',[x[i] for i in range(10,14)],'four steps',x[14])
print('b2: 22',[O[p][2] for p in pairs],' 13 all zero',all(O[h][2].zero() for h in TR if cl(h)==(1,3)),' 11 = 2 x 22:',all((O[(i,),(j,)][2]-O[p][2]*2).zero() for p in pairs for i,j in p),' b0,b1,b3 zero off the light walls:',all(O[h][n].zero() for h in TR for n in (0,1,3) if n<3 or cl(h)!=(1,2)))
def weights(h): a,b,g=L(len(h[0]),K),L(len(h[1]),K),L(len(h[0])+len(h[1]),K); return b+g-a,a+g-b,a+b-g
RS={S:[N(0),N(0),N(0)] for S in SUB}
for h in TR:
    ctr=[F(int(i in h[0])+int(i in h[1]),2) for i in range(4)]
    for S,mid,wt in zip((h[0],h[1],tuple(sorted(h[0]+h[1]))),([F(int(i in h[0]),2) for i in range(4)],[int(i in h[0])+F(int(i in h[1]),2) for i in range(4)],ctr),weights(h)):
        q=sum((k[i]*(ctr[i]-mid[i]) for i in range(4)),N(0)); b=O[h]
        RS[S][0]=RS[S][0]+b[4]*wt; RS[S][1]=RS[S][1]-q*b[3]*wt; RS[S][2]=RS[S][2]-q*q*b[2]*(wt*F(1,2))
nm=lambda S:''.join(str(i+1) for i in S)
print('balance at order 4, edge by edge (b4 | b3 | b2) and sum:')
for S in SUB: print('  ',nm(S).ljust(4),' | '.join(map(str,RS[S])),' = ',sum(RS[S],N(0)))
print('first part T(mm) =',sum((RS[S][0]*s0[IX[S]] for S in SUB),N(0)),'; split (with x) =',sum((sum(RS[S],N(0))*s0[IX[S]] for S in SUB),N(0)))
print('b4: 11',{nm(h[0]+h[1]):O[h][4] for h in TR if cl(h)==(1,1) and h[0]<h[1]},'\n    22',[O[p][4] for p in pairs],'\n    13',[O[(i,),tuple(j for j in range(4) if j!=i)][4] for i in range(4)],'\n    12 around each light ray:',{nm(T):sum((O[h][4] for h in TR if cl(h)==(1,2) and tuple(sorted(h[0]+h[1]))==T),N(0)) for T in SUB if len(T)==3})
