from math import log2
exec(open('term.py').read().split('for i in [')[0])
exec('def hleaf'+open('term.py').read().split('def hleaf')[1].split('for u in (')[0])
for a in [.15,.2,.21,.22,.23,.24,.25,.26,.27,.28,.29,.3,.32,.33,.34,.35]:
 b=a*2
 print(a, round(terms(a,500)[0]+1,4),round(hleaf((3-b-2*a)/32,2,3,160),4))
