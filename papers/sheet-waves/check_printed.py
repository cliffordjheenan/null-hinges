"""Exact check of section 4 from the printed formulas alone: the deficit responses (11)-(14), Table 1, the wave (15). kappa = 1/3. z = exp(iq/2); w a primitive cube root of 1, both roots at once."""
import sympy as sp, itertools as I
z,w,t=sp.symbols('z w t'); H=sp.Rational(1,2); q4=(0,0,0,1)
red=lambda e:sp.factor(sp.rem(sp.expand(e),w**2+w+1,w))
S=[s for n in range(1,5) for s in I.combinations(range(4),n)]; v=lambda s:tuple(int(i in s) for i in range(4)); srt=lambda *a:tuple(sorted(sum(a,())))
W=[sp.Integer(1),w,w**2]; C=(z+1/z)/2
s={x:sp.Integer(0) for x in S}
for i in range(3):
    j,k=[a for a in range(3) if a!=i]; s[(i,)]=s[(j,k)]=W[i]; s[(i,3)]=s[(j,k,3)]=W[i]*C
# the hinge responses as lists (coefficient, edge, base point), hinge based at 0
def lat(P,Q):
    P,Q=tuple(sorted(P)),tuple(sorted(Q)); o=[]; E=lambda *a:tuple(sum(c) for c in zip(*[v(x) for x in a])) if a else (0,)*4; neg=lambda a:tuple(-c for c in a); add=lambda *a:tuple(sum(c) for c in zip(*a))
    if len(P)==len(Q)==1:   # (11) times 1/4 of 4/3 beta: here 8/3 beta = 2 x (4/3 beta)
        i,j=P,Q; a,b=[(x,) for x in range(4) if (x,) not in(i,j)]
        o=[(2,srt(i,j),(0,)*4)]
        for c,d in((a,b),(b,a)): o+=[(1,c,E(i,j,d)),(1,c,neg(E(c,d))),(-1,srt(i,j,c),(0,)*4),(-1,srt(i,j,c),neg(E(c)))]
        return o+[(-1,srt(a,b),E(i,j)),(-1,srt(a,b),neg(E(a,b))),(1,(0,1,2,3),neg(E(a))),(1,(0,1,2,3),neg(E(b)))]
    if len(P)==1 and len(Q)==2:  # (12)
        i=P; j,k=(Q[0],),(Q[1],); l=[(x,) for x in range(4) if x not in P+Q][0]; O=(0,)*4
        return [(1,i,O),(-1,j,E(i,k)),(-1,k,E(i,j)),(-1,l,E(i,j,k)),(-1,srt(i,j),O),(-1,srt(i,k),O),(-1,srt(i,l),neg(E(l))),(1,srt(j,k),E(i)),(1,srt(j,l),E(i,k)),(1,srt(k,l),E(i,j)),(1,srt(i,j,k),O),(1,srt(i,j,l),neg(E(l))),(1,srt(i,k,l),neg(E(l))),(-1,srt(j,k,l),E(i)),(-1,(0,1,2,3),neg(E(l)))]
    if len(P)==1 and len(Q)==3:  # (13)
        i=P; o=[(2,Q,E(i))]
        for x in Q:
            r=tuple(y for y in Q if y!=x); o+=[(-1,r,E(i)),(-1,r,E(i,(x,)))]
            for y in r: o+=[(1,(x,),E(i,(y,)))]
        return o
    if len(P)==2 and len(Q)==2:  # (14)
        o=[]
        for x in S:
            o.append(((-1)**len(x),x,E(tuple(a for a in P if a not in x)) if any(a not in x for a in P) else (0,)*4))
        return o
    # reversed hinge: mirror image through the middle of the long edge
    R=E(P,Q); return [(c,e,add(R,neg(p),neg(v(e)))) for c,e,p in lat(Q,P)]
def resp(P,Q,d=None):   # 8/3 beta at the middle of the long edge; with d: derivative along d, divided by i
    m=[H*c for c in v(srt(P,Q))]; o=0
    for c,e,p in lat(P,Q):
        y=[p[a]+H*v(e)[a]-m[a] for a in range(4)]; o+=c*s[e]*z**(2*y[3])*(1 if d is None else sum(d[a]*y[a] for a in range(4)))
    return red(o)
HG=[(P,Q) for P in S for Q in S if not set(P)&set(Q)]; T1={(1,1):(2,2,2),(1,2):(0,0,4),(2,1):(0,0,4),(1,3):(-6,-2,6),(3,1):(-2,-6,6),(2,2):(-4,-4,8)}   # Table 1 times 3
nm=lambda e:''.join(str(a+1) for a in e)
def eqs(d=None):
    o={e:0 for e in S}
    for P,Q in HG:
        b=resp(P,Q,d); R=srt(P,Q); m=[H*c for c in v(R)]; c1,c2,c3=T1[len(P),len(Q)]
        for e,p,c in((P,(0,)*4,c1),(Q,v(P),c2),(R,(0,)*4,c3)):
            y4=m[3]-(p[3]+H*v(e)[3]); o[e]+=sp.Rational(c,3)*b*z**(2*y4)
    return {e:red(x) for e,x in o.items()}
print('hinges',len(HG)); r0=eqs(); print('the wave (15) satisfies all fifteen equations at every q:',all(x==0 for x in r0.values()))
print('hinges it bends:',[nm(P)+'|'+nm(Q) for P,Q in HG if resp(P,Q)!=0])
B=(z-1/z)/2   # i sin(q/2)
for name,d in(('d = (1,w,w^2,0)',[1,w,w**2,0]),('d = (1,w^2,w,0)',[1,w**2,w,0])):
    print(name); print('  (4/3)beta-prime / (i . i sin(q/2)), hinges crossing a slab, those not zero:')
    print('   ',{nm(P)+'|'+nm(Q):str(red(sp.cancel(resp(P,Q,d)/2/B))) for P,Q in HG if 3 in P+Q and resp(P,Q,d)!=0})
    print('    hinges in the sheet, not null, bent:',[nm(P)+'|'+nm(Q) for P,Q in HG if 3 not in P+Q and len(P+Q)==2 and resp(P,Q,d)!=0])
    r=eqs(d); print('  equations, over (3/8) i.i sin(q/2) . 4/3..:',{nm(e):str(red(sp.cancel(x/B/2*sp.Rational(1)))) for e,x in r.items() if x!=0}); print('  sum of s_S R_S =',red(sum(s[e]*r[e] for e in S)))
