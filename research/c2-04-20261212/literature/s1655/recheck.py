import prior as m
from prior import *
base=b
b=m.b=p.Path("refresh");b.mkdir(exist_ok=True)
exec(open("source.py").read().split('run(urls)')[0])
run({k:v for k,v in urls.items() if k not in ('paper','pre','auth','diam') and not k.startswith(('oas','cr'))})
for i in range(2):
 v=json.load(open(base/('oa'+str(i))));k=v['id'].split('/')[-1]
 run({'cite'+str(i):'https://api.openalex.org/works?filter=cites:'+k+'&per_page=200&select=title,id,publication_date,doi,abstract_inverted_index'})
grp='repo:the-omega-institute/trureturing repo:google-deepmind/formal-conjectures repo:lefttosolve2/open-math-agents repo:TheJustinSunPrize/awards repo:1337isnot1337/solved-conjectures '
for i,t in enumerate(['"path-pairable"','"1705.06068"','"quadratic APN" "non-bent"','"2510.12008"']):
 get(('gh'+str(i),'gh search/issues?q='+q(grp+t)+'&per_page=100'))
 time.sleep(3)
get(('open','gh search/repositories?q='+q('"path-pairable"')+'&per_page=50'))
