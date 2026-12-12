from hess import *
import json
J=[i for i in range(36) if term(i,i)]
T={(i,j):min((z for l,z in v),default=99) for i,j,v in json.load(open("cis"))}
def matrix(i,j):
 return min(int(3*term(i,j)),T.get((min(i,j),max(i,j)),99))
print(J)
for i in J:print(i,' '.join(str(matrix(i,j)).rjust(2) for j in J))
