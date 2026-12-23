"""P6 and P7 of review/attack.md. Usage: python null-hinges-attack-2.py <prop kappa | ratio>"""
import importlib.util, os, random, sys
from fractions import Fraction as F
from mpmath import mp, mpf, matrix, sqrt, lu_solve
sp=importlib.util.spec_from_file_location('a',os.path.join(os.path.dirname(os.path.abspath(__file__)),'null-hinges-attack.py')); A=importlib.util.module_from_spec(sp); sp.loader.exec_module(A)
def direction():
    v=[random.gauss(0,1) for _ in range(4)]; m=sum(v)/4; v=[mpf(x-m) for x in v]; m=sum(v)/4; v=[x-m for x in v]; N=sqrt(sum(x*x for x in v)); return [x/N for x in v]
random.seed(11)
if sys.argv[1]=='ratio':
    kap=mpf(3)/5; s=mpf(3)/5*mpf(4)/5*2/(6*mpf(1)/5)
    for t in range(4):
        a,b=A.speeds(kap,direction(),mpf('.01')); print(f'kappa 3/5 direction {t} |q| 0.01: difference over s {mp.nstr(abs(a-b)/s,7)}')
else:
    fr=F(sys.argv[2]); kap=mpf(fr.numerator)/fr.denominator
    for t in range(3):
        n=direction(); out=[]
        for q in (mpf('.08'),mpf('.04')):
            c=A.speeds(kap,n,q)[0]; tau=q*(1+c*q*q)*sqrt(4*kap-1)/2; k=[q*x+tau for x in n]; M=A.hess(kap,k)[4:15,4:15]
            for i in range(11): M[i,i]+=mpf(10)**-28
            x=matrix([mpf(random.random()) for _ in range(11)])
            for _ in range(4): x=lu_solve(M,x); x=x/mp.norm(x)
            full=[0]*4+[x[i] for i in range(11)]; big={}
            for (P,Q),r in A.H.items():
                v=abs(sum(mpf(z.numerator)/z.denominator*A.expj(sum(k[a]*(y[a]+mpf(A.e(S)[a])/2) for a in range(4)))*full[A.IX[S]] for (y,S),z in r.items())); w=A.cls(P,Q); big[w]=max(big.get(w,0),v)
            out.append((big['C']/big['A'],big['B']/big['A'],mp.norm(M*x)))
        print(f'kappa {fr} direction {t}: C over A {mp.nstr(out[0][0],4)} then {mp.nstr(out[1][0],4)} with |q| halved, factor {mp.nstr(out[0][0]/out[1][0],4)}; B over A {mp.nstr(out[0][1],4)}, {mp.nstr(out[1][1],4)}; equation left over {mp.nstr(out[1][2],2)}')
