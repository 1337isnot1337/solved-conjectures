from sympy import Matrix,diag
d=[2,3,1,12,3,12,18,3,45]
D=diag(*d)
for t in range(4):
 C=Matrix([[2,0,2,12,0,12,0,0,0],[0,0,0,12,6,0,18,6,0],[2,0,0,0,0,0,6-2*t,t,6+t],[12,12,0,0,0,24,36+4*t,12-2*t,72-2*t],[0,6,0,0,0,12,12-2*t,t,12+t],[12,0,0,24,12,0,24,0,96],[0,18,6-2*t,36+4*t,12-2*t,24,30,0,126],[0,6,t,12-2*t,t,0,0,0,24],[0,0,6+t,72-2*t,12+t,96,126,24,294]])
 assert C==C.T
 v=Matrix(d)
 tail=12*D+2*v*v.T-C-C*D.inv()*C
 print(t,(D.inv()*C).charpoly().as_expr().factor(),tail.rank(),tail.is_positive_semidefinite)
 print(tail)
 print('null',tail.nullspace()[-1].T)
