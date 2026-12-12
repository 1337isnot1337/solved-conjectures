import os
os.chdir('..')
exec(open('prior1508.py').read().split('with F.ThreadPoolExecutor')[0].replace('screen1508','screen887'))
url.clear()
for j,q in enumerate(['"proper conflict-free" "regular"','"odd coloring" "random regular"', '"proper conflict-free" AND "random"', '"random regular" AND "dynamic coloring"', '"odd chromatic number" "random"','"conflict-free" "random regular"']):
 url['randD'+str(j)]='https://api.datacite.org/dois?page%5Bsize%5D=100&query='+u.quote(q)
for j,q in enumerate(['"conflict-free" "random regular" in:title,body repo:1337isnot1337/solved-conjectures','"odd coloring" "regular" in:title,body repo:1337isnot1337/solved-conjectures','"proper conflict-free" "random regular" in:body', '"proper conflict-free" "4-regular" in:body', '"odd coloring" "4-regular" in:body','"random 4-regular" "coloring" in:title,body', '"random regular" "conflict-free" in:title,body,comments repo:google-deepmind/formal-conjectures repo:TheJustinSunPrize/awards repo:lefttosolve2/open-math-agents repo:the-omega-institute/trureturing']):
 url['randG'+str(j)]='gh:search/issues?per_page=100&q='+u.quote(q)
for j,q in enumerate(['odd coloring random regular', 'random regular conflict free', 'random regular chromatic number']):
 for a,b in [('randH','https://hexagonmath.org/api/v1/works?per_page=100&q='),('randP','https://data.palomar-registry.org/api/v1/results?q=')]:
  url[a+str(j)]=b+u.quote(q)
url.update({'randC':'https://api.crossref.org/works?rows=100&query.title='+u.quote('proper conflict free coloring random regular'),'randR':'gh:search/repositories?q='+u.quote('"conflict-free" "random regular"'),'randX':'https://export.arxiv.org/api/query?max_results=100&sortBy=submittedDate&search_query='+u.quote('(all:"proper conflict-free" OR all:"odd coloring" OR all:"odd colouring") AND all:"random regular"'),'randAI':'https://aixiv.online/search?q=random+regular+pcf'})
with F.ThreadPoolExecutor(max_workers=2) as ex:list(ex.map(save,url))
