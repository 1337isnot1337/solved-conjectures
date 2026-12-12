from pathlib import Path
import requests,json,subprocess,concurrent.futures,re
g=json.load(open("gitq"))['data']
api={}
for i,a in enumerate(g['q4']['nodes']):
 if 'nameWithOwner' in a and any(t in a['nameWithOwner'].lower() for t in ('lieb','permanent','immanant')):
  api['readme'+str(i)]='https://raw.githubusercontent.com/'+a['nameWithOwner']+'/HEAD/README.md'
for i,a in enumerate(g['q2']['nodes']):
 if 'permanental' in a.get('title','').lower():
  api['pr'+str(i)]=a['url'].replace('github.com/','api.github.com/repos/').replace('/pull/','/pulls/')
for name,url in [('openai','https://raw.githubusercontent.com/openai/math/main/CONTENTS.md'),('omega','https://trureturing.org/research'),('wiki','https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics'),('erdos','https://www.erdosproblems.com/search?q=permanental'),('day','https://erdosproblemaday.com'),('mathdisco','https://mathdiscoveries.org')]:api[name]=url
def get(k):
 try:
  r=requests.get(api[k],timeout=22);Path(k).write_bytes(r.content)
  z=' '.join((r.json().get('body','') or '').split()) if k.startswith('pr') else ' '.join(r.text.split())
  print(k,r.status_code,z[:227] if k.startswith(('readme','pr')) else re.findall('(?i).{0,30}permanental[- ]dominance.{0,40}',z)[:2],flush=True)
 except Exception as e: print(k,str(e)[:90])
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(get,api))
