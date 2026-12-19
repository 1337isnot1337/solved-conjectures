from g import *
for k in range(15):
 print(k, [g(*norm(i,i+2*k+1,k)) if i%2 else g(*norm(i+2*k+1,i,k)) for i in range(k+1,k+41)])
