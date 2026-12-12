from math import *
def cmax(r,beta,p):
 L=2/(1-beta)
 return max(sum(abs((p-1+L)/4-abs(j-i)/2)for i in range(p)) for j in range(p))/r**2
for r in range(11,19):
 print(r,min((round(32*cmax(r,i/100,r+1)/((i/100-1/(2*r))**2),2),i/100) for i in range(50,95)))
