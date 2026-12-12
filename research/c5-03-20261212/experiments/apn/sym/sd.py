s=open('k.py').read()
s=s.replace(" print(n,d,'r'", """ X=[((a+(a<<t))%m,a,t) for a in K for t in range(1,(n+1)//2) if (a+(a<<t))%m in Q and A[(a+(a<<t))%m]==1]
 Y=[(a,t) for a in K for t in range(1,(n+1)//2) if A[(a+(a<<t))%m]==1]
 U=[(a,t) for a in K for t in range(1,(n+1)//2) if A[(a+(a<<t))%m]==1 and P[(a+(a<<t))%m]==1]
 if n==2*r+1:print(n,d,r,len(K),len(X),len(Y),len(U), min([bin(a).count('1') for a in K]),[t for z,a,t in X if a==K[0]])
 return
 print(n,d,'r'""")
exec(s)
