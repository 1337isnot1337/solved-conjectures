import concurrent.futures, json, re
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import urlopen, Request
from urllib.error import HTTPError
from types import SimpleNamespace
D=Path(__file__).parent
pattern=re.compile(r'prime.power conjecture|projective plane|erd.?s\D{0,12}723|E0723',re.I)
jobs={}
for repo in ['the-omega-institute/trureturing','google-deepmind/formal-conjectures','TheJustinSunPrize/awards','lefttosolve2/open-math-agents','PrincipiaMathOrg/math-solutions']:
  for q in ['"prime power conjecture"','"projective plane"','"Erdos" "723"']:
    jobs[(repo,q)]=('https://api.github.com/search/issues',{'q':f'repo:{repo} {q}','per_page':50},'gh')
for name,url in [('openai', 'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md'),('ulam','https://www.ulam.ai/research/erdos723.pdf'),('palomar','https://data.palomar-registry.org/api/v1/results')]:
  jobs[(name,'')]=(url, {'q':'prime power conjecture'} if name=='palomar' else {},name)
def run(item):
  key,(url,params,kind)=item
  try:
    try:
      response=urlopen(Request(url+('?' + urlencode(params) if params else ''),headers={'User-Agent':'ResearchBibliography'}),timeout=10)
    except HTTPError as e:
      response=e
    data=response.read()
    r=SimpleNamespace(status_code=response.code, ok=response.code==200, headers=response.headers, content=data, text=data.decode(errors='replace'), json=lambda:json.loads(data))
    if kind=='gh' and r.ok:
      j=r.json()
      return dict(key=key,status=r.status_code,count=j.get('total_count'),results=[(i['html_url'],i['title']) for i in j.get('items',[])])
    if kind=='ulam' and r.ok and r.content[:4]==b'%PDF':
      (D/'ulam-723.pdf').write_bytes(r.content)
    return dict(key=key,status=r.status_code,type=r.headers.get('Content-Type'),matches=[m.group() for m in pattern.finditer(r.text)][:20] if kind!='ulam' else [])
  except Exception as e:
    return dict(key=key,error=str(e))
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
  out=list(pool.map(run,jobs.items()))
(D/'venue-followup.json').write_text(json.dumps(out,indent=2))
for x in out: print(x)
