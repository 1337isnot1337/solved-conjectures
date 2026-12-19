import json,requests,os,concurrent.futures,pathlib,urllib.parse,subprocess,sys,time,hashlib
from urllib.parse import quote
p=pathlib.Path('rescreen')
urls=json.load(open('urls.json'))
for f in ('supp.py','extra.py'):
 env={}
 exec(open(f).read().split('with concurrent.futures.')[0],env)
 urls.update(env['D'])
for i,t in enumerate(['creators.name:Peng AND "permutable"','creators.name:Lopez AND "permutations"','creators.name:Park AND "3-free"','"two" AND "permutable sets"','"197" AND "permutable"','"Erdos197"','"10.4064/aa-34-1-81-90"']):
 urls['new'+str(i)]='https://api.datacite.org/dois?query='+quote(t)+'&page%5Bsize%5D=50&sort=-created'
for i,t in enumerate(['197','permutable sets','3-AP-free','monotone arithmetic progressions']):
 urls['hy'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(t)+'&per_page=100'
 urls['py'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(t)
urls.update({'citestwo':'https://api.openalex.org/works?filter=cites:W1005731694&select=title,doi,abstract_inverted_index&per_page=100','mainrefs':'https://api.crossref.org/works/10.4064/aa-34-1-81-90'})
json.dump(urls,open(p/'checkurls.json','w'))
def get(n):
 loc=p/n
 try:
  r=requests.get(urls[n],timeout=35)
  loc.write_bytes(r.content)
  flag=('same' if os.path.isfile(n) and open(n,'rb').read()==r.content else 'changed')
  print(n,r.status_code,len(r.content),flag,flush=True)
 except Exception as e:print(n,str(e)[:120],flush=True)
with concurrent.futures.ThreadPoolExecutor(3) as ex:
 list(ex.map(get,urls))
print('done')
