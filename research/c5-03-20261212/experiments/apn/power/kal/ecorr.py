from faft import *
if __name__=='__main__':
 for m in (2,4,6,8,10):
  d=go(m)
  globals().update(d)
  JF=FF-G*ch(X).conj()*Ah[lg[a^1]]
  assert max(abs((JF+1+es/G)[1:]))<1e-5
  print('norm5',m,stat(JF),stat(JF*Ah))
  print('tjJ')
  print(twists(JF))
  print('tAJ')
  print(twists(JF*Ah))
  idx=n//3
  print('pow5',m,tuple(map(lambda u:int(u[idx]),cls(JF))))
