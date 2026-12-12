import math as m
for t in [.686,.69,.692,.695,.697,.7,.702]:
 z2=t+t*t;z4=z2+t**4
 pr=[t/z2,t**2/z2,t/z4,t**2/z4,t**3/z4,t**4/z4]
 ex2=sum(p*j for p,j in zip(pr,[1,2]))
 ex4=sum(p*j for p,j in zip(pr[2:],[1,2,2,4]))
 print('t',t,'z',round(z2,4),round(z4,4),'prob',[round(p,4) for p in pr],'ex',round(ex2,4),round(ex4,4))
 for cost in [.14,.16,.18,.2,.22]:
  b=.263+.5*m.log(t)
  c2=10*(m.log(z2)-2*b)+cost*ex2
  c4=10*(m.log(z4)-4*b)+cost*ex4
  # continuous worst of no input
  lam=-m.log(1-pr[0])/pr[0]
  g= m.log(1+cost/lam)+cost/lam*m.log(pr[0]*(lam+cost)/cost)
  print(cost,round(c2,4),round(c4,4),'continuous2',round(g,4),'diff',round(g-c2,4))
