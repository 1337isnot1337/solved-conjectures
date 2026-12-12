from analysis3 import *
for i in [5,13,14,15,16]:
 z=rays[i];d=dict(zip(V,z));d.update({(y,x):v for (x,y),v in d.items()});d.update({(x,x):0 for x in range(5)})
 print(i,z)
 for e in E:
  out=[]
  for f in E:
   a,b=e;c,g=f
   x=d[a,c]+d[b,g];y=d[a,g]+d[b,c]
   out.append(str(min(x,y))+['~','+','-'][(y>x)-(x>y)]+str(abs(x-y)))
  print(str(E.index(e)),d[e],*out)
