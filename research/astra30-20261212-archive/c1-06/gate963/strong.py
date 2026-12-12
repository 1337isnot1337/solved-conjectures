exec(open('markers.py').read().split('for a in [')[0])
def mark(a,N=1024):
 return 1+sum(psi(1+(n-1)/a)/(n*(n-1))for n in range(2,N))+(log2(N/a)+1.5)/N
for a in [.1,.125,.13,.14,.143,.145,.15,.154,.155,.16,.17,.18]:
 print(a,round(mark(a),4),round(hleaf((1-a)/16,2,3,180),4))
