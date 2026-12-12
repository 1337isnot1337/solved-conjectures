from bins2 import *
import contextlib,io
pr=[]
for h,s1,fr in [(2,.095,.87),(H,S,.98),(H,S*1.03,1.)]:
 tmax=(2*b+s1*(1+h/3)-1)/(2*r-1)*fr
 pr.append(dict(H=h,s=s1,T=tmax,typ=6,alpha=1/3))
def batch(flags,omit=()):
 st=[]
 for param in pr:
  prob=bins(**param,flags=flags,omit=omit)
  with contextlib.redirect_stdout(io.StringIO()):ans=run(prob)
  st.append(ans.status)
 return st
if __name__=='__main__':
 z='xcrfsQADCMRaX'
 for k0 in ['Q','c','s','f','r','C','A','R','M','a','D']:
  flags=z.replace(k0,'')
  st=batch(flags)
  print('drop',k0,flags,st,flush=True)
  if st==[2]*len(pr):z=flags
 avoid=[]
 for key in ['z','A','price','pair','edge','mp','q','rv','p']:
  st=batch(z,avoid+[key]);print(key,st,flush=True)
  if st==[2]*len(pr):avoid.append(key)
 print('final',z,avoid,flush=True)
