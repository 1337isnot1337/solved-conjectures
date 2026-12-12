from identify import C,mass
import json,pickle,math
from fractions import Fraction as F
class Data(pickle.Unpickler):
 def find_class(self,mod,n):raise ValueError((mod,n))
def read(path):return Data(open('numeric/'+path+'.pkl','rb')).load()
def profiles(z):
 return [sorted({tuple(a) for a in z['Rprofiles'][r]},key=lambda a:(len(a),a)) for r in range(410)]
def test(s,u):
 deck=json.load(open("decks.json"))
 cert=json.load(open("cert.json"))
 data=list(zip(cert['descriptors'],cert['descriptor_numerators']))
 w=[s]*5+[u];S=sum(w)
 m=C()
 for j,*n in deck:
  m[j]+=mass(n,w)
 assert sum(m.values())==S**10
 e=read('u8_decomp');profil=profiles(e)
 a=read('u8_decomp_all')
 assert all(len(d)==90 for d in a['decomp'])
 Ed=[C() for _ in range(410)];All=[C() for _ in range(410)]
 for j,wgt in m.items():
  if not wgt:continue
  for t,rc in [(e,Ed),(a,All)]:
   for r,x,y in t['decomp'][j]:
    rc[r][tuple(x),tuple(y)]+=wgt
 assert sum(sum(d.values())for d in Ed)==90*10*s*s*S**8
 print('weights',w,'p',F(10*s*s,S*S),'target',F(2*s*s,S*S))
 out=[];bad=[]
 mn=[math.inf]*410
 for i,(row,c) in enumerate(data):
  kind=row['kind'];r=row['root'];d=All[r]
  a0=sum(d.values())
  if not a0:continue
  assert a0%(90*S*S)==0
  if kind=='k8':
   colors=dict(zip(profil[r],row['sides'],strict=True))
   z=sum(h for (x,y),h in Ed[r].items() if colors[x]==colors[y])
   mn[r]=min(mn[r],z)
   if S*S*z<2*s*s*a0:out.append((z/a0,i,r,z,a0,c,len(colors),len(Ed[r])))
  if kind=='horn':
   cycle=list(map(tuple,row['cycle']))
   h0=sum(d[x,y] for x in cycle for y in cycle)-4*sum(d[cycle[i-1],y]for i,y in enumerate(cycle))
   if h0<0:bad.append((i,r,h0,a0,c))
 print('violations',len(out),len(bad))
 print('smallest',sorted(out)[:4],bad[:3])
 print('total versus',float(sum(q for q in mn if q<math.inf)/(90*S**10)),float(F(2*s*s,S*S)))
 if out:
  _,i,r,z,a0,c,_,_=min(out,key=lambda h:(h[-1],h[2],h[1]))
  print('simplest',i,r,z,a0,c, len(Ed[r]),len(profil[r]))
  colors=dict(zip(profil[r],data[i][0]['sides']))
  print([(x,y,wt,colors[x],colors[y]) for (x,y),wt in sorted(Ed[r].items())][:14])
  print('display',data[i])
 if bad:
  i=bad[0][0];print('horn',data[i])
if __name__=='__main__':
 test(1,0)
 test(4,5)

