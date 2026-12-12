import re,sys,json
a=json.load(open('inventory.json'))
regex=re.compile(sys.argv[1],re.I)
for k,x in a.items():
 if regex.search(x['title']):
  cc=x['comments']['nodes'];q=cc[-1] if cc else x
  print(k,x['title'][:78],q.get('createdAt','')[:16],re.sub(r'\s+',' ',q.get('body',''))[:88])
