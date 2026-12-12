from glue import *
def f(X,m):
 R=[]
 for i in range(len(X)):
    a=(X[i],);pos=i
    while len(a)<m:
        u=score(a)[1]
        pos+=1
        while pos<len(X) and X[pos]<=u:pos+=1
        if pos==len(X):break
        a+=(X[pos],)
    if len(a)==m:R.append((a,score(a),i,pos))
 return R
for X in [tuple(range(17)),(0,2,3,5,6,8,9,10,11,12,14,15,17,18,20,21,23)]:
 print(f(X,6)[:3])
