import sys,os,random,importlib.util,numpy as np
from fractions import Fraction as F
P=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','null-hinges','code'); sp=importlib.util.spec_from_file_location('s',P+'/shake-stable.py'); S=importlib.util.module_from_spec(sp); sp.loader.exec_module(S)
def arr(R):
    k=list(R); return np.array([a for a,b,s in k]),np.array([b for a,b,s in k]),np.array([s for a,b,s in k],float),np.array([R[t] for t in k])
def mat(T,q,th,der=False):   # Hermitian symbol at z=e^{i th}; derivative in th
    a,b,s,v=T; e=v*np.exp(1j*(s@(np.array(q)+th))); e=e*1j*s.sum(1) if der else e
    M=np.zeros((15,15),complex); np.add.at(M,(a,b),e); return M
def krein(T,q,th,k):       # signs of v* M'(th) v on the k-dimensional kernel, sliding removed by holding the four single edges
    M=mat(T,q,th)[4:,4:]; w,V=np.linalg.eigh((M+M.conj().T)/2); i=np.argsort(abs(w))[:k]; D=mat(T,q,th,True)[4:,4:]; Vk=V[:,i]
    X=Vk.conj().T@D@Vk; return abs(w[i]).max(),np.linalg.eigvalsh((X+X.conj().T)/2)
random.seed(7); DIR={'axis':[3,-1,-1,-1],'pair':[1,1,-1,-1],'face':[1,-1,0,0],'generic':[1,-.3,-1.1,.4]}
for i in range(4): v=[random.gauss(0,1) for _ in range(4)]; m=sum(v)/4; DIR['random%d'%i]=[a-m for a in v]
