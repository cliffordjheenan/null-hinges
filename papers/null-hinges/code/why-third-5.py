"""The split shared out over the triangles, nothing dropped, exact. K(k) = sum over triangles of a(-k) b(k): a = change of squared area, b = (area x bend)/(16 area^2). With s = s0 + x (the grid settled, order k^2),
the split is E = sum over triangles of a0 b4 - a1 b3 + a2 b2. Earlier only a2 b2 was kept. Check: the total against E4 of no-split-proof, one fixed ratio at every ruler."""
import importlib.util, os, random
from fractions import Fraction as F
from math import isqrt
here=os.path.dirname(os.path.abspath(__file__))
def load(n):
    s=importlib.util.spec_from_file_location(n,os.path.join(here,n+'.py')); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
NS,WX=load('no-split-proof'),load('walls-exact'); Q,SUB,VEC=NS.Q,NS.SUB,NS.VEC; IX={s:i for i,s in enumerate(SUB)}
TR=[(X,Y) for X in SUB for Y in SUB if not set(X)&set(Y)]; cl=lambda h:tuple(sorted((len(h[0]),len(h[1])))); CL=((1,1),(2,2),(1,3),(1,2))
L=lambda m,k:F(m)-k*m*m
def A2(h,k): a,b,g=L(len(h[0]),k),L(len(h[1]),k),L(len(h[0])+len(h[1]),k); return 2*(a*b+b*g+a*g)-a*a-b*b-g*g
pts=[F(2,7),F(3,4),F(2,5),F(3,5),F(4,5),F(6,7),F(5,9),F(7,8)]; B={p:WX.W.bends(4*p) for p in pts}
def rules(kap):
    """bend rule / (16 area^2) at kap: (rule)(4k-1) is a polynomial (checked at spare points); for light walls the common factor 3k-1 is divided out first"""
    R={}
    for h in TR:
        light=cl(h)==(1,2); f=lambda p:(4*p-1)/(A2(h,p) if light else 1); d={}
        for key in set().union(*(B[p][h] for p in pts)):
            ys=[B[p][h].get(key,F(0))*f(p) for p in pts]; g=lambda x:WX.lagr(pts[:5],ys[:5],x); assert all(g(p)==y for p,y in zip(pts[5:],ys[5:])),(h,key)
            v=g(kap)/(4*kap-1)/(1 if light else A2(h,kap)); 
            if v!=0: d[key]=v
        R[h]=d
    return R
def share(kap,k,m,R):
    M=NS.mats(NS.table(kap),k); hh=[[x*y for y in m] for x in m]; s0=NS.edges(hh); x,_=NS.solve(M[0],[-z for z in NS.app(M[2],s0)]); total=NS.E4(M,hh,hh)[0]
    # phases i^n absorbed: powers q^n/n! with signs 1,1,-1/2,-1/6,1/24 (order 1 and 3 carry i and -i: product a1 b3 real)
    out={}
    for h in TR:
        u=[int(i in h[0]) for i in range(4)]; v=[int(i in h[1]) for i in range(4)]; c=[F(a+b,2) for a,b in zip(u,v)]
        ph=lambda y:sum((k[i]*y[i] for i in range(4)),Q(0))
        def orders(items):
            o=[Q(0)]*5
            for e,y,w in items:
                q=ph(y); p=Q(1); t=[]
                for n in range(5): t.append(p); p=p*q
                s=s0[e]
                for n,f in enumerate((1,1,F(-1,2),F(-1,6),F(1,24))): o[n]=o[n]+s*t[n]*(w*f)
                for n,f in enumerate((1,1,F(-1,2))): o[n+2]=o[n+2]+x[e]*t[n]*(w*f)
            return o
        a,b,g=L(len(h[0]),kap),L(len(h[1]),kap),L(len(h[0])+len(h[1]),kap)
        ar=orders([(IX[h[0]],[F(-z,2) for z in v],b+g-a),(IX[h[1]],[F(z,2) for z in u],a+g-b),(IX[tuple(sorted(h[0]+h[1]))],[F(0)]*4,a+b-g)])
        be=orders([(e,[sh[i]+F(VEC[e][i],2)-c[i] for i in range(4)],w) for (e,sh),w in R[h].items()])
        assert be[0]==0 and be[1]==0                      # an even or evenly growing change of ruler is flat
        # orders 1 and 3 are i*(..): a(-k) flips the sign of odd orders; (-i a1)(i b3) = a1 b3
        parts=(ar[0]*be[4],ar[1]*be[3],ar[2]*be[2]); t=out.setdefault(cl(h),[Q(0)]*3); out[cl(h)]=[p+q for p,q in zip(t,parts)]
    return total,out
def root(z):
    if z<0: return None
    p,q=isqrt(z.numerator),isqrt(z.denominator); return F(p,q) if p*p==z.numerator and q*q==z.denominator else None
def planes(n,seed=5):
    random.seed(seed); K=F(1,3); g=lambda x,y:NS.dot(x,y)-sum(x,Q(0))*sum(y,Q(0)); res=[]
    while len(res)<n:
        a,b,c=(random.randint(-5,5) for _ in range(3))
        if a+b+c==0 or a*b*c==0: continue
        k=[Q(z,0,-3) for z in (a,b,c,F(-(a*b+a*c+b*c),a+b+c))]; V=[]
        while len(V)<2:
            v,w=([Q(random.randint(-3,3),0,-3) for _ in range(4)] for _ in range(2))
            if g(w,k)==0: continue
            v=[x-y*(g(v,k)/g(w,k)) for x,y in zip(v,w)]
            if g(v,v)!=0: V.append(v)
        v,w=V; w=[x-y*(g(v,w)/g(v,v)) for x,y in zip(w,v)]; r=-(g(w,w)/g(v,v)).a; s=root(-r/3)
        if not s: continue
        for sg in (1,-1): m=[x+Q(0,sg*s,-3)*y for x,y in zip(w,v)]; assert g(m,m)==0 and g(m,k)==0; res.append((k,m))
    return res
show=lambda o:{c:[str(z) for z in o[c]] for c in CL}
if __name__=='__main__':
    P=NS.P; U=NS.U; axes=[([1,0,0],[0,1,0],[0,0,1]),([F(1,3),F(2,3),F(2,3)],[F(2,3),F(1,3),F(-2,3)],[F(2,3),F(-2,3),F(1,3)])]
    print('CHECK away from our shape: total of the triangle parts / the true split')
    for kap,t in ((F(5,16),F(1,2)),(F(13,36),F(2,3)),(F(13,16),F(3,2)),(F(29,100),F(2,5))):
        R=rules(kap)
        for n,a,b in axes:
            c=lambda v:[sum(v[j]*P[j][i] for j in range(3)) for i in range(4)]
            k=[Q(z+t*w,0,-1) for z,w in zip(c(n),U)]; m=[Q(z,w,-1) for z,w in zip(c(a),c(b))]; tot,o=share(kap,k,m,R); S=sum((z for v in o.values() for z in v),Q(0))
            print('  kappa',kap,'split',tot,' ratio',(S/tot) if tot!=0 else S,' by kind',{q:str(sum(o[q],Q(0))/tot) for q in CL} if tot!=0 else '')
    print('AT 1/3: parts [a0 b4, a1 b3, a2 b2] by kind of triangle; light walls are (1, 2)'); R=rules(F(1,3)); al=True
    for i,(k,m) in enumerate(planes(8)):
        tot,o=share(F(1,3),k,m,R); S=sum((z for v in o.values() for z in v),Q(0)); al&=(S==0 and tot==0)
        print('  plane',i,'split',tot,'sum',S,'| zero kinds:',[c for c in CL if sum(o[c],Q(0))==0],'| zero columns:',[j for j in range(3) if sum((o[c][j] for c in CL),Q(0))==0])
        if i<2: print('    ',show(o))
    print('all zero:',al)
