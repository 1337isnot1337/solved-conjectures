from pathlib import Path
from random import Random
Rng=Random(3312)
exec(Path('research/paired-four-term-equations/check_integers.py').read_text().split('if __name__')[0])
count=0
for b in COEFFICIENTS:
 h=len(COEFFICIENTS[b])-1
 for s in range(b):
  for delta in range(h):
   N=s+2*h+2+delta
   m,c=assemble(b,s,N)
   n=b*N+s
   # Use the convolved expression and the unexpanded p from the proof.
   z,u,v=([Rng.randrange(-8,9)for _ in range(i)]for i in (n-1,n-b,n-b))
   def prod(x,y):return sum(a*b for a,b in zip(x,y))
   def sq(x):return prod(x,x)
   def T(x,d):return [a-b for a,b in zip(x+[0]*d,[0]*d+x)]
   def H(x):return [sum(x[max(0,i-b+1):i+1]) for i in range(n-1)]
   def p(x):
    a1,a2,a3=(*COEFFICIENTS[b],0)[:3]
    return (16*a1*sq(x)+4*a2*sq(T(x,1))+a3*sq(T(T(x,1),1)))*(D//1600000)
   def F(x):return D*sq(x)+b*p(H(x))//2
   g=(b-s)*sq(T(z,N))+s*sq(T(z,N+1))
   w=g*D-b*p(z)+F(u)+F(v)+4*D*(prod(z,H(u)[b-1::b])+prod(z[::-1],H(v)[b-1::b]))
   x=z+u+v
   require(w==prod(x,[prod(row,x)for row in m]))
   # Test inserting one entire matrix block
   t,q=assemble(b,s,N+h)
   first=sum(c[:s+h],[]);last=sum(c[s+h:],[])
   old=first+last
   new=sum(q[:s+h]+q[s+2*h:],[])
   middle=sum(q[s+h:s+2*h],[])
   l=sum(c[s:s+h],[]); r=sum(c[s+h:s+2*h],[])
   a=extract(m,l,l);bmat=extract(m,l,r)
   require(a==extract(t,middle,middle))
   require(extract(t,new[len(first)-len(l):len(first)],middle)==bmat)
   require(extract(t,middle,new[len(first):len(first)+len(l)])==bmat)
   for i in l:
    for j in r:m[i][j]=m[j][i]=0
   require(extract(m,old,old)==extract(t,new,new))
   for i in middle:
    require(not any(t[i][j] for j in new[:len(first)-len(l)]+new[len(first)+len(l):]))
   count+=1
 print(b,count,'direct and insertion',flush=True)
