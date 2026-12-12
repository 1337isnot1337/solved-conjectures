def test(h,L):
 pmax=min(1,(1+h)/2)
 if L>pmax:return None
 dmin=max(4*L-1-h,6*L-1-3*h)
 m=(1+2*L)/9
 M=(dmin+4*pmax)/(7*dmin+4)
 B=3*(L-m)/dmin
 b=L-M
 return [m-1+b*(1+2*L-h), m+L-B, m+L-h-max(0,(1-h)*B)]
for i in range(50,121,5):
 h=i/100
 for j in range(750,1001):
  z=test(h,j/1000)
  if z and min(z)>=0:
   print(h,j,round((.47+.45*h),3),[round(k,4) for k in test(h,max(.75,.47+.45*h))] if .47+.45*h<=1 else '');break
