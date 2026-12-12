import re, html,os
for i in [0,1,3,4,11,13]:
 p='p'+str(i)
 if not os.path.exists(p+'.res'): continue
 t=open(p+'.res',errors='ignore').read()
 s=re.sub(r'<(script|style)\b[\s\S]*?</\1>', '',t,flags=re.I)
 s=html.unescape(re.sub('<[^>]+>', ' ',s))
 lines=[l for l in (re.sub(r'\s+', ' ',l).strip() for l in s.splitlines()) if l]
 open(p+'.txt','w').write('\n'.join(lines))
