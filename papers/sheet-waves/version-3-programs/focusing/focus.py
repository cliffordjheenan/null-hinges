"""Focusing at one sheet: the checks. Run: python3 focus.py (needs numpy)
Marks, set before this version ran:
 F1 linear term of the patch's signed area = sum of w_j (phi_j - phi_i), relative error below 1e-12; quadratic term = F_i, below 1e-12
 F2 cell C > 0 and the corner's equation: F_i <= 0 with no exception, and < 0 unless phi is affine on the star
 F3 cell C < 0: some solution of the corner's equation has F > 0, at every such corner; with four neighbours, every solution that is not affine
 F4 control: with the equation not imposed F > 0 occurs"""
import numpy as np
rng=np.random.default_rng(1)
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
area=lambda P:.5*sum(cr(P[k],P[(k+1)%len(P)]) for k in range(len(P)))
cot=lambda a,b:a@b/abs(cr(a,b))
def grads(Y,f):
    n=len(Y); return np.array([np.linalg.solve(np.array([Y[k],Y[(k+1)%n]]),[f[k],f[(k+1)%n]]) for k in range(n)])
def patch(Y,g,u):
    n=len(Y); return area([p+u*g[k] for k in range(n) for p in (Y[k],Y[(k+1)%n])])
e1=e2=0; pos=ex2=weak=0; neg=ex3=four=ex4=0; ctl=ctln=0; N=0
for it in range(30000):
    n=int(rng.integers(3,9)); th=np.sort(rng.uniform(0,2*np.pi,n)); d=np.diff(np.append(th,th[0]+2*np.pi))
    if d.max()>3.0 or d.min()<.12: continue
    N+=1
    Y=(rng.uniform(.3,2,n)*np.array([np.cos(th),np.sin(th)])).T
    w=np.array([cot(Y[k-1],Y[k-1]-Y[k])+cot(Y[(k+1)%n],Y[(k+1)%n]-Y[k]) for k in range(n)])
    f0=rng.normal(size=n); g0=grads(Y,f0); sc=(g0**2).sum()+area(Y)+abs(w).sum()*abs(f0).max()
    if N<=3000:
        a0,ap,am=area(Y),patch(Y,g0,1),patch(Y,g0,-1)
        e1=max(e1,abs((ap-am)/2-w@f0)/sc); e2=max(e2,abs((ap+am)/2-a0-area(g0))/sc)
        ctl+=area(g0)>0; ctln+=1
    C=area(grads(Y,(Y**2).sum(1)))/4
    f=f0-w*(w@f0)/(w@w); g=grads(Y,f); F=area(g)/(g**2).sum()
    if C>1e-6:
        pos+=1; ex2+=F>1e-12
        aff=np.linalg.matrix_rank(np.column_stack([Y,f]),tol=1e-9)<3
        weak+=(F>-1e-13) and not aff
    elif C<-1e-6:
        neg+=1
        # matrix of F on the solutions of the corner's equation
        L=np.array([grads(Y,e).ravel() for e in np.eye(n)]).T
        J=np.zeros((2*n,2*n))
        for k in range(n):
            m=(k+1)%n; J[2*k,2*m+1]+=.5; J[2*k+1,2*m]-=.5
        Q=L.T@(J+J.T)/2@L; B=np.linalg.svd(w[None])[2][1:].T; top=np.linalg.eigvalsh(B.T@Q@B)[-1]
        ex3+=top<=1e-12
        if n==4: four+=1; ex4+=not area(g)>0
print(N,"corners, 3 to 8 neighbours")
print("F1 linear term",e1,"quadratic term",e2)
print("F2 cell positive:",pos,"corners; F > 0 in",ex2,"; F = 0 without phi affine in",weak)
print("F3 cell negative:",neg,"corners; no solution with F > 0 in",ex3,"; four neighbours:",four,"; F not positive in",ex4)
print("F4 control, no equation: F > 0 in",ctl,"of",ctln)
