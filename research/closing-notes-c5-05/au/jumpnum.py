import numpy as np
def get(b,t,step=.1,num=200):
 a=1-b
 omega=np.exp(1j*np.pi*b)
 s=np.exp(step*np.arange(-num,num+1))
 z=omega*s**b
 h=(1+s)/(1+s**a/omega);tau=t**b
 v=z[:,None];w=z[None,:];f=h[:,None];g=h[None,:]
 def func(v,w,f,g):return (tau-w)*(f-g)/(v-w)
 with np.errstate(divide='ignore',invalid='ignore'):
  J=func(v,w,f,g)
 np.fill_diagonal(J,(tau-z)*s/(b*z)*((1+s**a/omega)-(1+s)*a*s**(a-1)/omega)/(1+s**a/omega)**2)
 N=(func(v,w.conj(),f,g.conj())-J).real/2
 d=np.sqrt(s/((s+t)*h.imag))
 M=t**(a/2)/np.pi*d[:,None]*N*d[None,:]*step
 return s,(M+M.T)/2
if __name__=='__main__':
 for b in [.45,.375,1/3,.32,.26,.2,.12,.07,.01,.001]:
  x,M=get(b,1,.15,200)
  eig=np.linalg.eigvalsh(M)
  print(b,' '.join('%.4g'%k for k in [eig[0],eig[-1],np.abs(eig).sum(),np.linalg.norm(M), np.max(np.abs(M).sum(axis=0)), np.sum(np.abs(M[200])),M[200,200]/.15]))
