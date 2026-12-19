from prodmat import *
def check(P,extra=False):
 X=[([1] if extra else [])+list(q)+[0]*(len(P)*2-len(q)) for q in P]
 for j in range(len(X)):
    for i in range(len(X)-1,j-1,-1):
        if X[i][j]<0:return 'fail',i,j,float(X[i][j])
        if X[i][j]>0 and i>j:
            if not X[i-1][j]:return 'zero',i,j
            v=f(X[i][j],X[i-1][j])
            for a in range(j,len(P)+1):
                X[i][a]-=v*X[i-1][a]
 return 'ok'
for c in [1,2,3,4,6,10,20,60]:
 T,P,U,J=mat(c,N=15)
 V=[[int(i>=0) for j in range(1)] for i in range(len(P)+1)]
 for m in range(12):
    for i in range(len(P)-m):
        V[i].append(sum(v*V[j][m]for j,v in enumerate(P[i])))
 print(c,check(T),check(P),check(P,True),check(J),check([v for v in V[:8]]))
