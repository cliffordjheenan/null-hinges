"""Section 5, exact. A: the closure rule (turns round an edge add to zero, modulo the edge) on the bends of the nudged wave, all fifteen edges, with positions. B: the area changes of the ride (Table 2). C: the sum is zero from the closure relations alone, a and p free."""
import sympy as sp, io, contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(open('check_printed.py').read())
def bend(P,Q,x,d):  # bend of the first-order change, divided by i, hinge based at x, phase and d.x included
    m=[H*c for c in v(srt(P,Q))]; X=[x[a]+m[a] for a in range(4)]; return z**(2*X[3])*(resp(P,Q,d)+sum(d[a]*X[a] for a in range(4))*resp(P,Q))
for name,d in(('(1,w,w^2,0)',[1,w,w**2,0]),('(1,w^2,w,0)',[1,w**2,w,0])):
    ok=True; hits=0
    for e in S:
        tot=[0]*4
        for P,Q in HG:
            R=srt(P,Q)
            for role,x,third in((P,(0,)*4,v(R)),(Q,tuple(-c for c in v(P)),tuple(-c for c in v(P))),(R,(0,)*4,v(P))):
                if role==e:
                    b=bend(P,Q,x,d); hits+=1
                    for a in range(4): tot[a]+=b*third[a]
        # zero modulo e: components outside e vanish, inside e all equal
        ins=[red(tot[a]) for a in e]; out=[red(tot[a]) for a in range(4) if a not in e]; good=all(o==0 for o in out) and all(red(i-ins[0])==0 for i in ins); ok&=good
    print('A closure round all fifteen edges, d =',name,ok,'terms',hits)
half=lambda P,Q:red(sum(c*s[e]*z**(-2*(p[3]+H*v(e)[3]-H*v(srt(P,Q))[3])) for c,e,p in zip([sp.Rational(x,3) for x in T1[len(P),len(Q)]],(P,Q,srt(P,Q)),((0,)*4,v(P),(0,)*4))))
print('B area changes, hinge + reverse, over (8/3) cos(q/2):',{nm(P)+'|'+nm(Q):str(red(sp.cancel((half(P,Q)+half(Q,P))/(sp.Rational(8,3)*C)))) for P,Q in HG if 3 in Q}); print('  in the sheet:',{nm(P)+'|'+nm(Q):str(half(P,Q)) for P,Q in HG if 3 not in P+Q})
a,p=sp.symbols('a p'); m=-a-2*p; n=a+p; b=-n; print('C a + b - p - 2m - 2n =',sp.expand(a+b-p-2*m-2*n))
