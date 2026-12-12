from bins2 import *
flags='xcrfsQADCMRaX'
for al in [1/3,.3]:
 for h,s1,fr in [(2,.095,.87),(H,S,.9),(H,S,1.),(H,S,.98),(H,S*1.03,1.),(2.5,.08,.92)]:
  tmax=(2*b+s1*(1+h/3)-1)/(2*r-1)*fr
  print('run',al,h,s1,fr,flush=True)
  prob=bins(H=h,s=s1,T=tmax,typ=6,flags=flags,alpha=al)
  run(prob,detail=(fr==1))
