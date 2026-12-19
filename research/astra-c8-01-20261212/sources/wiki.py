from pathlib import Path
import bs4,requests,concurrent.futures as cf,sys
def article(x):
 dest=Path('p644/'+x+'.wiki')
 if not dest.exists():
  r=requests.get('https://erdosproblems.ai/wiki/research/erdos_644/'+x,timeout=35)
  if not r.ok:print(x,r.status_code);return
  m=bs4.BeautifulSoup(r.content,'html.parser')
  for tag in m.select('span.katex'):
   a=tag.select_one('annotation')
   if a:tag.replace_with(a.get_text())
  tag=m.find('article') or m.find('main') or m
  clean=[' '.join(p.get_text(' ',strip=True).split()) for p in tag.select('h1,h2,h3,h4,p,li,div.math,span.katex-display') if not p.find_parent(['li'])]
  dest.write_text('\n'.join(clean))
 print(x,dest.stat().st_size)
with cf.ThreadPoolExecutor(3) as pool:list(pool.map(article,sys.argv[1:]))
