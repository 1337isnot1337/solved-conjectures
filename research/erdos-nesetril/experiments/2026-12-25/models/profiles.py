from raw import *
def bits(m):return [i for i in range(m.bit_length())if m>>i&1]
def profile(v,a,d):
 u=bits(a[v])
 return sorted((d[x],sum((a[x]&a[y]).bit_count()-1 for y in u if x!=y),sorted((a[x]&a[y]).bit_count()-1 for y in u if y!=x))for x in u)
if __name__=='__main__':
 prof={}
 for w,a,r,d in readfile():
  for v in d:
   if d[v]!=5:continue
   p=profile(v,a,d)
   key=' '.join(str(i)+'/'+str(j)+':'+''.join(map(str,l)) for i,j,l in p)
   prof[key]=max(prof.get(key,0),w)
 print(len(prof))
 for k,w in sorted(prof.items(),key=lambda t:-t[1])[:30]:print(w,k)
