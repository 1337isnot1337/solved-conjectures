exec(open('markers.py').read().split('for a in [')[0])
for a in [0,.05,.1,.15,.2,.25,.3,.4]:
 print(a,[(q,round(min(hleaf((1-a)/16,q,h,110)for h in range(1,5)),3))for q in (2,3,4,5,6,10,20)])
