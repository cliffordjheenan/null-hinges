"""P6 again, worst case over both polarizations. Usage: python null-hinges-attack-3.py <kappa>"""
import importlib.util, os, random, sys
from fractions import Fraction as F
from mpmath import mp, mpf, matrix, sqrt, eighe
here=os.path.dirname(os.path.abspath(__file__)); sp=importlib.util.spec_from_file_location('a',os.path.join(here,'null-hinges-attack.py')); A=importlib.util.module_from_spec(sp); sp.loader.exec_module(A); mp.dps=40
fr=F(sys.argv[1]); kap=mpf(fr.numerator)/fr.denominator; random.seed(29)
for t in range(5):
    v=[random.gauss(0,1) for _ in range(4)]; m=sum(v)/4; v=[mpf(x-m) for x in v]; m=sum(v)/4; v=[x-m for x in v]; N=sqrt(sum(x*x for x in v)); n=[x/N for x in v]; out=[]
    for q in (mpf('.08'),mpf('.04'),mpf('.02')):
        c=sum(A.speeds(kap,n,q))/2; tau=q*(1+mp.re(c)*q*q)*sqrt(4*kap-1)/2; k=[q*x+tau for x in n]; M=A.hess(kap,k)[4:15,4:15]; M=(M+M.H)/2; E,Q=eighe(M)
        o=sorted(range(11),key=lambda i:abs(E[i])); V=[[mpf(0)]*4+[Q[i,j] for i in range(11)] for j in o[:2]]; G={}
        for w in 'AC':
            rows=[[sum(mpf(z.numerator)/z.denominator*A.expj(sum(k[a]*(y[a]+mpf(A.e(S)[a])/2) for a in range(4)))*x[A.IX[S]] for (y,S),z in r.items()) for x in V] for (P,R),r in A.H.items() if A.cls(P,R)==w]
            G[w]=matrix([[sum(r[i].conjugate()*r[j] for r in rows) for j in (0,1)] for i in (0,1)])
        X=G['A']**-1*G['C']; tr=mp.re(X[0,0]+X[1,1]); dt=mp.re(X[0,0]*X[1,1]-X[0,1]*X[1,0]); out.append(sqrt((tr+sqrt(abs(tr*tr-4*dt)))/2)); gap=abs(E[o[2]])/abs(E[o[1]])
    print(f'kappa {fr} direction {t}: worst C over A {[mp.nstr(x,5) for x in out]}, factors {mp.nstr(out[0]/out[1],4)} {mp.nstr(out[1]/out[2],4)}; third eigenvalue over second {mp.nstr(gap,3)}',flush=True)
