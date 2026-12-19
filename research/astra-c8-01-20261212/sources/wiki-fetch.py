import requests,os,sys,concurrent.futures
from pathlib import Path
from bs4 import BeautifulSoup
d=Path(os.environ['d'])/'p644'
def get(n):
 try:
    f=d/(n+'.wikitext')
    if not f.exists():
      u='https://erdosproblems.ai/wiki/research/erdos_644/'+n
      r=requests.get(u,timeout=35)
      r.raise_for_status()
      s=' '.join(BeautifulSoup(r.content,"html.parser").stripped_strings)
      f.write_text(s)
    s=f.read_text()
    print(n,len(s),s.splitlines()[3][:237],flush=True)
 except Exception as e:print(n,repr(e)[:92])
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(get,sys.argv[1:]))
