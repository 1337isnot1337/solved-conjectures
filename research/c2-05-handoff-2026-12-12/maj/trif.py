from median import prob
def marg(k):
 u=[prob(k-1-b,b,1)for b in range(k)]
 h=(k-1)/2
 p,i,j=max(((u[i]*(j-h)+u[j]*(h-i))/(j-i),i,j) for i in range(k)for j in range(i+1,k)if i<=h<=j)
 print(k,round(p*3*k,3),i,j, [round(y,3)for y in u[:10]])
for i in range(2,20):marg(i)
