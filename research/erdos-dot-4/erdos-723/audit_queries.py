import concurrent.futures,json,urllib.request,urllib.parse
from pathlib import Path
def req(name,url):
 try:
  r=urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'prior-art-research','Accept':'application/json'}),timeout=18)
  body=r.read().decode(errors='replace')
  Path('audit',name+'.json').write_text(body)
  obj=json.loads(body)
  if isinstance(obj,dict):
   data=obj.get('items') or obj.get('data') or obj.get('results') or obj.get('message',{}).get('items',[]) or []
   print(name,r.status,obj.get('total_count',obj.get('meta',{})),len(data),[str(x.get('title',x.get('attributes',{}).get('titles','')))[:105] for x in data[:12] if isinstance(x,dict)])
  else: print(name,r.status,len(obj))
 except Exception as e:print(name,str(e))
Q=lambda u,**kw:u+'?'+urllib.parse.urlencode(kw)
todo={}
for k,t in enumerate(['"prime power conjecture"','"finite projective planes"','"projective plane of order 12"','"Erdos 723"','"complete set of mutually orthogonal Latin squares"']):
 todo[f'datacite{k}']=Q('https://api.datacite.org/dois',query=t,**{'page[size]':50})
 for name,url in [('hexagon','https://hexagonmath.org/api/v1/works'),('palomar','https://data.palomar-registry.org/api/v1/results')]:
  todo[f'{name}{k}']=Q(url,q=t.strip('"'),per_page=100)
for k,repo in enumerate(['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','PrincipiaMathOrg/math-solutions','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']):
 todo[f'github{k}']=Q('https://api.github.com/search/issues',q=f'repo:{repo} "prime power conjecture"',per_page=100)
with concurrent.futures.ThreadPoolExecutor(8) as ex:list(ex.map(lambda u:req(*u),todo.items()))
