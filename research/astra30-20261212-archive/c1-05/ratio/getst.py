import re
data=[]
for s in open('grid.log'):
 if not s.startswith('PASS'):continue
 a,b,c,d,e,f,g,k=map(int,re.findall(r'-?\d+',s));data.append((a,b,c,d,e,f,g))
table='\n'.join('    '+str(x)+',' for x in data)
open('stcheck.py','w').write(open('stcheck.in').read().replace('_TABLE_',table))
