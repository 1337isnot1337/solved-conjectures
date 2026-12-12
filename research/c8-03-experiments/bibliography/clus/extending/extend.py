exec(open('../status.py').read().split('q={')[0])
q={}
for i,t in enumerate(['2105.06798','Tutte polynomial of regular graphs','high girth graphs','Bencs Csikvari','Tutte girth','Bethe regular graphs','random cluster growth']):
 q['hex'+str(i)]='https://hexagonmath.org/api/v1/works?q='+quote(t)+'&per_page=100'
 q['pal'+str(i)]='https://data.palomar-registry.org/api/v1/results?q='+quote(t)
for i,t in enumerate(['"Tutte" AND "girth"','"Bencs" AND "Tutte"','"Tutte" AND "regular graphs"','"2105.06798"','"Tutte" AND "large girth"','"connected spanning subgraphs" AND "girth"','"negative" AND "Tutte polynomial" AND "regular"']):
 q['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(t)+'&page%5Bsize%5D=100'
q['oa']='https://api.openalex.org/works/https://doi.org/10.1016/j.jctb.2022.08.003'
q['ss']='https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.jctb.2022.08.003/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'
q['ix']='https://aixiv.online/search?q=Tutte+regular+graph'
q['cr']='https://api.crossref.org/works?query.title=Tutte+polynomials+regular+graphs&rows=25'
q['publ']='https://csikvarip.web.elte.hu/publ.html'
with concurrent.futures.ThreadPoolExecutor(3) as pool:list(pool.map(get,q.items()))
if Path('oa').exists():get(('cit','https://api.openalex.org/works?filter=cites:'+json.load(open('oa'))['id'].split('/')[-1]+'&per_page=200'))
for f in ('ss','cr'):
 if not Path(f).exists():continue
 d=json.load(open(f))
 for a in (d['data'] if f=='ss' else d['message']['items']):print(f,str(a['citingPaper']['title'] if f=='ss' else a.get('title',''))[:117])
for f in sorted(Path('.').glob("dc*")):
 for a in json.load(open(f))['data']:
  t=a['attributes']['titles'][0]['title']
  if re.search(r'tutte|cluster|potts|regular graph|large girth|connected spanning',t,re.I):print(f,a['id'],t[:110])
