from pathlib import Path
from bs4 import BeautifulSoup as Soup
import subprocess,os,sys,json,re,time
W=Path(os.environ['W'])
R=os.environ['R']
sha=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
d=W/'checks'/sha/'preview'
d.mkdir(exist_ok=True,parents=True)
slug=sys.argv[1]
def fetch(*cmd,data=None):
 return subprocess.check_output(['gh','api',*cmd],input=data)
for file in sys.argv[2:]:
 src=Path(file).read_text()
 raw=fetch('-H','Accept: application/vnd.github.raw+json',f'repos/{R}/contents/{file}?ref={sha}').decode()
 assert raw==src,file
 if file.endswith(('.py','.json','.cpp')):
  print('matches raw',file)
  continue
 cache=d/(file.replace('/','-')+'.html')
 if not cache.is_file():
  cache.write_bytes(fetch('markdown','--input','-',data=json.dumps({'text':src,'mode':'gfm','context':R}).encode()))
  time.sleep(.6)
 doc=Soup(cache.read_text(),'html.parser')
 math=doc.select('math-renderer')
 tables=doc.select('table')
 fields=[(len(t.select('tbody tr')),len(t.select('thead th'))) for t in tables]
 print(file,'math',len(math),'tables',fields[:5])
 if file.startswith('results/'):
  for t in tables:
   for row in t.select('tbody tr'):
    assert len(row.select('td'))==len(t.select('thead th')),(file,row.text)
  print('sample',math[0].get('data-line','') if math else '',str(math[-1].get_text(strip=True))[:72] if math else '',[x.get_text(' ',strip=True)[:77] for x in doc.select('table tr:nth-child(2)')][:3])
 else:
  out=[a.find_parent('tr') or a.find_parent('p') for a in doc.select('a[href]') if slug in a['href']]
  print('result',[(a.get_text(' ',strip=True) if a else '')[:138] for a in out][:1])

