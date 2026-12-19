import venues as v
from urllib.parse import urlencode as u
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('slim')
v.urls={'ce.pdf':'https://arxiv.org/pdf/2103.03350','cej.pdf':'https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2023/0014/0003/JOC-2023-0014-0003-a001.pdf','ev.pdf':'https://escholarship.org/content/qt6v3257b1/qt6v3257b1_noSplash_f28b728b4150f302678ba15caa193085.pdf','dong.pdf':'https://arxiv.org/pdf/2410.13758','dcj.pdf':'https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf','saad.pdf':'https://research-information.bris.ac.uk/files/69067649/burrrosta0416.pdf','costello':'https://www.math.ucsd.edu/~kcostell/','elvin':'https://gabriel-elvin.github.io/','mathscinet':'https://zbmath.org/?q=arXiv%3A2103.03350','z':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','ai':'https://aixiv.online/search?q=Costello+Elvin','tr':'https://trureturing.org/research','ea':'https://www.erdosproblems.com/search?q=Costello','u':'https://www.ulam.ai/research','report':'https://www.erdosproblemaday.com/'}
for j,t in enumerate(['2103.03350','2410.13758','2410.21651']):
 v.urls['ss'+str(j)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+t+'/citations?fields=title,abstract,year,externalIds&limit=1000'
 v.urls['oa'+str(j)]='https://api.openalex.org/works/https://doi.org/10.48550/arXiv.'+t
for p in glob.glob('ehs/*.tree')+['s176/lee-t','s176/omega-t']:
 t=json.load(open(p));a=[z['path'] for z in t['tree'] if re.search(r'Costello|Elvin(?!g)|2103[.\-]03350|2410[.\-]13758|[Mm]onochrom.{0,30}(?:solution|equation)|[Rr]amsey.?[Mm]ultiplicity|[Cc]ommon.{0,9}[Ee]quation',z['path'],re.I)];print(p,len(a),a[:8])
for j,q in enumerate(['"Costello" "Elvin"','"2103.03350"','"arithmetic Ramsey multiplicity"','"monochromatic solutions" "limit"','"monochromatic solutions" "equations"','"costello-elvin"','"multiplicity constants" "linear"','"2410.13758"','"common equations"','"monochromatic proportion"','prefix:10.83295 AND monochromatic','creators.name:Elvin AND monochromatic','creators.name:Costello AND monochromatic','"linear equations" "uncommon"','"limiting" "monochromatic"','"non-flag" "regularity"','"Ramsey multiplicity" "arithmetic"','"Dong" "monochromatic solutions"','"minimum fraction" "monochromatic"']):
 v.urls['dc'+str(j)]='https://api.datacite.org/dois?'+u({'query':q,'page[size]':85})
 if j in (1,2,3,4,5,7,8,9):
  t=q.replace('"','')
  v.urls['hx'+str(j)]='https://hexagonmath.org/api/v1/works?'+u({'q':t,'per_page':80})
  v.urls['pm'+str(j)]='https://data.palomar-registry.org/api/v1/results?'+u({'q':t})
  v.urls['oaQ'+str(j)]='https://api.openalex.org/works?'+u({'filter':'title.search:'+t,'per_page':50})
for j,q in enumerate(['"monochromatic solutions"','"Costello" AND all:"Elvin"','"common equations"','"Ramsey multiplicity"','"linear equations over the integers"','"monochromatic" AND all:"uncommon"']):
 v.urls['cross'+str(j)]='https://api.crossref.org/works?'+u({'query.bibliographic':q,'rows':50})
 v.urls['arx'+str(j)]='https://export.arxiv.org/api/query?'+u({'search_query':'all:'+q,'sortBy':'submittedDate','sortOrder':'descending','max_results':100})
v.urls={k:x for k,x in v.urls.items() if k.startswith(("dc","cross","pm","hx","arx","ss","oa","tr"))};v.urls.update({"new":"https://raw.githubusercontent.com/openai/math/main/CONTENTS.md","omni":"https://raw.githubusercontent.com/rteammco/omni-color/HEAD/README.md","disco":"https://mathdiscoveries.org","aixiv":"https://aixiv.online/problems/erdos-1186","cd":"https://api.semanticscholar.org/graph/v1/paper/DOI:10.4310/joc.2023.v14.n3.a1/citations?fields=title,abstract,year,externalIds&limit=75"})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=1))
with ThreadPoolExecutor(5) as ex:list(ex.map(v.get,list(v.urls)))
for j in ['oa0','oa1','oa2']:
 if (v.f/j).exists():
  a=json.load(open(v.f/j));print(a['title'],a['id'],a['cited_by_count']);v.urls[j+'cited']='https://api.openalex.org/works?filter=cites:'+a['id'].split('/')[-1]+'&per_page=200';v.get(j+'cited')
