exec(open("prior1508.py").read().split('with F.ThreadPoolExecutor')[0].replace('screen1508','screen228'))
url.clear()
import glob,base64
li=set()
for f in glob.glob('repos*.res'):
 for ent in json.load(open(f))['items']:
  if '151' in ent['full_name'] or ent['full_name'].startswith('21ybv'):li.add(ent['full_name'])
for i,n in enumerate(sorted(li)):
 url['rr'+str(i)]='gh:repos/'+n+'/readme'
fields='https://erdosproblems.ai/wiki/library/extremal_graph_theory/erdos_1992_covering_cliques_graph_vertices'
for j,v in enumerate([fields+'/problem_1',fields+'/problem_3','https://www.erdosproblems.com/forum/claims/151','https://api.openalex.org/works?filter=cites:W2086357278&per_page=125','https://emis.muni.cz/classics/Erdos/cit/76605063.htm','https://combinatorica.hu/~p_erdos/1992.html','https://www.renyi.hu/~p_erdos/','https://users.renyi.hu/~p_erdos/','https://www.erdosproblems.com/610','https://www.erdosproblems.com/forum/thread/610','https://en.wikipedia.org/w/api.php?action=parse&page=List_of_unsolved_problems_in_mathematics&format=json','https://www.renyi.hu/~zstuz/','https://zenodo.org/api/records/24753679','https://www.erdosproblems.com/151/claims','gh:repos/the-omega-institute/trureturing/issues/9934/comments?per_page=100','https://aixiv.online/search?q=erdos+151']):
 url['e'+str(j)]=v
with F.ThreadPoolExecutor(max_workers=3) as ex: list(ex.map(save,url))
for ff in glob.glob('rr*.res'):
 d=json.load(open(ff));t=base64.b64decode(d['content']).decode('utf-8','ignore')
 open(ff+'.txt','w').write(t)
 print(ff,d.get('html_url',''),t[:90].replace('\n',' '))
