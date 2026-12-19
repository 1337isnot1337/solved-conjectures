import collections,json,re,os,pathlib
d=pathlib.Path(os.environ['ST'])
p=json.load(open('prior/all-comments.json'))
o=json.load(open(d/'open.json'))
c={};where={}
for x in o:
 n=x['number'];a=p.get(str(n),[]);c[n]=len(a);where[n]=x['comments'];recent=[z for z in a if z['created_at']>'2026-12-12T06:09:00Z']
 if recent: print(n,' '.join(recent[-1]['body'].split())[:118])
 for z in a:
  if re.search(r'Green12|Green (?:Problem )?(?:#)?12\b|M.bius ladder|sidorenko.*K.?5,5',z['body'],re.I):print('Ladder hit',n,z.get('html_url',z.get('url','')))
print(len(p),sum(c.values()),sum(where.values()),[(i,c[i],where[i]) for i in c if c[i]!=where[i]][:20])
