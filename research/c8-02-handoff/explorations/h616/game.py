import numpy as np
from scipy.optimize import linprog
from itertools import combinations as comb
from functools import lru_cache
letters='ABCDEFGHIJKLMNO'
class Game:
 def __init__(self,n,extra=0,index=0,sym=False):
  self.n=n
  self.V=letters[:n]
  self.sets=[''.join(b) for k in range(2,n+1) for b in comb(self.V,k)]
  self.l=len(self.sets)+2+extra
  self.nm=self.sets+['m','R']+list(range(extra)); self.extra=np.eye(self.l)[len(self.sets)+2:]
  self.m,self.R=np.eye(self.l)[len(self.sets):len(self.sets)+2]
  self.i=[[],[],[]];self.e=[[],[],[]]
  self.add(self.m,1,'m')
  self.add(3*self.m+2*self.m*0-self.R,-2,'upper','<')
  for x in self.V:self.add(self.w(x)-self.R,0,'rank'+x,'<')
  for b in comb(self.V,2):self.add(self.w(b)-self.m,0,'pair'+''.join(b))
 def w(self,inc='',exc='',threshold=None):
  a=set(inc);b=set(exc)
  if threshold==None:threshold=len(a)
  return np.array([int(len(a.intersection(u))>=threshold and b.isdisjoint(u)) for u in self.sets]+[0]*(self.l-len(self.sets)),float)
 def red(self,S):
  return np.array([max(0,len(set(S)&set(u))-1) for u in self.sets]+[0]*(self.l-len(self.sets)),float)
 def add(self,expr,rhs,name,sg='>'):
  if sg=='=':c=self.e
  else:
   c=self.i
   if sg=='>':expr=-expr;rhs=-rhs
  c[0].append(expr);c[1].append(rhs);c[2].append(name)
 def zero(self,S):self.add(self.w(S),0,'zero'+S,'=')
 def empty(self,S):
  S=''.join(sorted(S));self.zero(S)
  self.add(self.red(S)-(len(S)-3)*self.R,0,'red'+S,'<')
 def minimum(self,S='AB'):self.add(self.w(S)-self.m,0,'min'+S,'=')
 def witness(self,ab,c,avoid=''):
  self.add(self.w(ab,c),1,'avoid'+ab+c)
  for d in avoid:self.empty(ab+c+d)
 def solve(self,obj=None,du=False,vec=False):
  if obj is None:obj=self.R
  kw={};
  for c,t in zip([self.i,self.e],['ub','eq']):
   if c[0]:kw['A_'+t]=np.array(c[0]);kw['b_'+t]=np.array(c[1])
  self.sol=linprog(obj,**kw,method='highs',options={'threads':1})
  if self.sol.success:
   if du:
    for c,ms in zip([self.i,self.e],[self.sol.ineqlin.marginals,self.sol.eqlin.marginals]):print(' '.join('%s=%.3g'%(n,v) for n,v in zip(c[2],ms) if abs(v)>1e-7))
   if vec:print(' '.join('%s=%.3g'%(n,v) for n,v in zip(self.nm,self.sol.x) if abs(v)>1e-7))
   return round(self.sol.fun,7)
  return self.sol.message[:25]
def basic(n=6):
 g=Game(n);g.minimum()
 g.witness('AB','C')
 g.witness('AB','D','C')
 g.witness('AC','E','B')
 g.witness('BC','F','A')
 return g
if __name__=='__main__':
 g=basic()
 print(g.solve(du=True,vec=True))
