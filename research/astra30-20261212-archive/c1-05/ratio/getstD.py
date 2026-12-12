import re
data=[]
for s in open('gridD.log'):
 if not s.startswith('PASS'):continue
 a,b,c,d,e,f,g,h,k=map(int,re.findall(r'-?\d+',s));data.append((a,b,c,d,e,f,g,h))
table='\n'.join('    '+str(x)+',' for x in data)
open('stcheckD.py','w').write(open('stcheckD.in').read().replace('_TABLE_',table))
