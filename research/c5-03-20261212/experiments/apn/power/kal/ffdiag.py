from newff import *
for m in [2,4]:
 d=forms(m);globals().update(d)
 for j,c in enumerate(a[1:4],1):
  p=r[:,None,None];tt=p^1
  w=r[None,None,:];zz=r[None,:,None];b=mul(w,c)
  sg=(w!=mul(p,zz))*psi[mul(cb(zz^sq(p)),iv(sq(w^mul(p,zz))))]
  s0=(ch(1^p^zz^b)*sg).sum()
  s1=(ch(1^p^zz^b)*sg*(tt!=0)*psi[mul(b,iv(sq(tt)))]).sum()
  l0=zz;l1=mul(c,l0^iv(sq(tt)))
  cp=l0^mul(l1,p)
  phase=mul(l0,tt)^mul(sq(p),cp)
  amp=ch(l0).conj()*(tt!=0)
  fc=(psi[phase]*amp*((cb(w)^mul(cp,w)^l1==0).sum(axis=2,keepdims=True)-1)).sum()
  z=mul(l0,sq(tt));vv=mul(c,z^1);uu=z^vv;bb=mul(tt,vv)
  fx=(psi[phase]*amp*((cb(w)^mul(uu^bb,w)^bb==0).sum(axis=2,keepdims=True)-1)).sum()
  phase2=uu^bb^mul(uu,mul(iv(tt),iv(tt)))^mul(uu,iv(tt))
  vv0=mul(uu,iv(uu^1));x=X[j]
  amp2=ch(x)*ch(x^vv0).conj()*ch(bb).conj()
  fy=(psi[phase2]*amp2*((cb(w)^mul(uu^bb,w)^bb==0).sum(axis=2,keepdims=True)-1)).sum()
  bb=zz;uu=V[:,None,None];cp=uu^bb
  phase3=uu^bb^mul(mul(x,Z[:,None,None]),iv(bb))
  amp3=J[j][:,None,None]*ch(bb).conj()*(r!=1)[:,None,None]
  fz=(psi[phase3]*amp3*((cb(w)^mul(cp,w)^bb==0).sum(axis=2,keepdims=True)-1)).sum()
  used=mul(zz,iv(zz^1));Bb=mul(used,sq(zz)^uu)
  pha4=uu^Bb^mul(mul(x,Z[:,None,None]),iv(Bb))
  f0=(psi[pha4]*J[j][:,None,None]*ch(Bb).conj()*(r!=1)[:,None,None]).sum()
  f1=(psi[phase3]*amp3).sum()
  rh0=mul(sq((v^1)[:,None,None]),iv(zz^1))
  rh1=mul(cb((v^1)[:,None,None]),iv(mul(mul(zz,zz^1),zz^v[:,None,None])))
  f5=(psi[mul(x^1,rh0)^mul(x,rh1)]*J[j][:,None,None]*ch(Bb).conj()*(r!=1)[:,None,None]).sum()
  print('stages',m,j,'F s0 s1 g*fc fx fy fz f0 f1 f5',list(map(lambda z:tuple(map(int,pair(z))),[F[j],s0,s1/G,fc,fx,fy,fz,f0,f1,f5])))
