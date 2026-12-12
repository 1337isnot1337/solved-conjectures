exec(open('approx.py').read().split('q=8;')[0])
y=[0,1,.666,.5293,.4838,.59,.67,.75,1]
for (a,b,d),p,h in sorted(tab(8),key=lambda t:t[0][2]):
 r=p*sqrt(y[a]*y[b])+h*sqrt((1-y[a])*(1-y[b]))
 if d==1 or r>.75: print(a,b,d,'%.7f'%r, '%.6f'%((a*b/32)**.25))
