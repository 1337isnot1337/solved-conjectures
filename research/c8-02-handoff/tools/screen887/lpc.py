import os
os.chdir('..')
exec(open('prior1508.py').read().split('with F.ThreadPoolExecutor')[0].replace('screen1508','screen887'))
url.clear()
for j,q in enumerate(['"conflict-free" "choosable"','"conflict-free" "choosability"', '"proper conflict-free" AND "list"','"list" AND "h-conflict-free"', '"PCF" AND "coloring" AND "Cranston"','"2508.20521"','"proper conflict-free" AND "Cranston"']):
 url['dl'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"proper conflict-free" in:title,body,comments repo:1337isnot1337/solved-conjectures','"proper h-conflict-free" in:title,body,comments repo:1337isnot1337/solved-conjectures','"pcf" "choosability" in:body', '"2508.20521"', '"Cranston" "conjecture 47"', '"proper conflict-free" "list" in:body', '"h-conflict-free" in:title,body,comments repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards repo:lefttosolve2/open-math-agents repo:the-omega-institute/trureturing', '"Cranston" "conflict" repo:1337isnot1337/solved-conjectures']):
 url['lgh'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['proper conflict-free list', 'proper conflict free choosability', 'Cranston Liu', 'h-conflict-free']):
 for a,b in [('lhex','https://hexagonmath.org/api/v1/works?per_page=100&q='),('lpal','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
url.update({'lpcabs':'https://arxiv.org/abs/2508.20521','lpcross':'https://api.crossref.org/works?rows=100&query.title='+u.quote('proper conflict free list coloring'),'lpr':'gh:search/repositories?q='+u.quote('"proper conflict-free" list'),'lpx':'https://export.arxiv.org/api/query?max_results=100&sortBy=submittedDate&search_query='+u.quote('all:"proper conflict-free" AND (all:"list" OR all:"choosability")'),'lpai':'https://aixiv.online/search?q=proper+conflict+free+list','lpcF':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds25/pdf/'})
with F.ThreadPoolExecutor(max_workers=2) as ex:list(ex.map(save,url))
