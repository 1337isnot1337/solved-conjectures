import sys,struct
f=sys.argv[1];w=[];r=open('O5.dat','rb')
for line in open(f):
 key,*v=line.split()
 assert r.read(10)==bytes(map(int,key))
 v=list(map(int,v));assert len(v)==30 and all(sum(v[j:j+6])==0 for j in range(0,30,6))
 w.append(v)
assert len(w)==6222
mapping=[[6*i+(u//(6**(4-i)))%6 for i in range(5)]for u in range(6**5)]
z=[];bad=0;lo=None;hi=0
S=list(struct.iter_unpack('<HH',open('S6.dat','rb').read()))
for j in range(0,len(S),6):
 score=0
 for q,v in S[j:j+6]:
  a=w[q]
  score+=sum(a[k]for k in mapping[v])
 if score==0:z.append(j//6)
 elif score<0:bad+=1
 elif lo is None or score<lo:lo=score
 if score>hi:hi=score
 if not j:print('mono',score,flush=True)
print('orbits',len(S)//6,'min+',lo,'max',hi,'zeros',len(z),'negative',bad,flush=True)
assert bad==0 and len(z)==4710
assert z==[i[0]for i in struct.iter_unpack('<q',open('faceB.z.npy','rb').read()[128:])]
