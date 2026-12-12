from collections import Counter
from bisect import bisect
h=[int(l.split()[1]) for l in open("h37") if len(l.split())==2 and l[0].isdigit()]
def v(n):return (n&-n).bit_length()-1
def stat():
 for k in range(12,38,2):
  upper=bisect(h,2**k)
  left=bisect(h,2**(k-2))
  g=h[left:upper]; d=Counter(v(n)for n in g)
  print(k,len(g),min(b-a for a,b in zip(g,g[1:])),[d[i]for i in range(5)],d.most_common(3),round(sum(v(n)for n in g)/len(g),2))
 print('last odd', [y for y in h if y%2][-10:])
 print('last adjacent', [y for y,z in zip(h,h[1:]) if z==y+1][-9:])
 p=Counter()
 for n in h[-5000:]:
  k=v(n); j=n//(2<<k); r=1<<k
  occ=h[bisect(h,j-r):bisect(h,j+r)]
  p[len(occ)]+=1
 print('number of dyadic parents',p.most_common(9))
 for n in h[-14:]:
  k=v(n);j=n//(2<<k);r=1<<k
  print(n,k,j,h[bisect(h,j-r):bisect(h,j+r)][:3])
if __name__=='__main__':stat()
