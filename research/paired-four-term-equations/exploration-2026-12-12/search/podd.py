import venues as v
from urllib.parse import urlencode as u
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json,glob,re
v.f=Path('podd')
v.urls={'wiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics','db':'https://mathdb.com/p/365375/odd-length-linear-equations-are-uncommon-over-the-integers','dbapi':'https://api.mathdb.com/problems/365375','mani':'https://www.nityamani.com/research/','dong':'https://www.dingdingdong.com/','tidor':'https://www.jonathantidor.com/','pham':'https://web.stanford.edu/~huypham/','ss':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.37236/14013/citations?fields=title,year,externalIds,abstract&limit=1000','oa':'https://api.openalex.org/works?filter=cites:W4403580073&per_page=50','math':'https://raw.githubusercontent.com/openai/math/main/CONTENTS.md','at':'https://aixiv.online/search?q=uncommon+equations','tr':'https://trureturing.org/research','joc':'https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p46','map':'https://arxiv.org/abs/2410.13758'}
pat=r'365375|2410[.\-]13758|[Uu]ncommon.?[Ee]quation|odd.{0,28}uncommon|uncommon.{0,28}(integers|odd)|([Dd]ong|[Tt]idor).{0,24}([Mm]ani|[Pp]ham)|[Cc]ommonness|[Cc]ostello.{0,8}[Ee]lvin'
for p in glob.glob('ehs/*.tree')+['s176/lee-t','s176/omega-t']:
 t=json.load(open(p));a=[z['path'] for z in t['tree'] if re.search(pat,z['path'],re.I)];print(p,len(a),a[:6])
for p in ['s176/lee-r','p1186/omega.txt','p1186/disco.txt','p1186/openai','p1186/teorth','comments.json','open.json']:
 x=Path(p).read_text();print(p,[x[max(0,m.start()-22):m.end()+40]for m in re.finditer(pat,x,re.I)][:8])
for j,q in enumerate(['"odd-length linear equations"','"uncommon over the integers"','"Dong" "Tidor" "uncommon"','"365375" "equation"','"linear equations" "commonness"','"monochromatic" "odd" "uncommon"','"Dong" "Mani" "monochromatic"','"2410.13758"','"odd" "commonness"','"uncommonness" "equations"','"Costello" "Elvin" "conjecture"','"10.37236/14013"','prefix:10.83295 AND uncommon','"uncommon linear"','"odd" "linear equations" "monochromatic"','"odd-length" "Ramsey"','creators.name:Tidor AND common','"uncommon" "integers"','"equations" "arithmetic Ramsey"']):
 v.urls['dc'+str(j)]='https://api.datacite.org/dois?'+u({'query':q,'page[size]':70})
 if j in (0,1,3,4,7,13):
  t=q.replace('"','')
  v.urls['hx'+str(j)]='https://hexagonmath.org/api/v1/works?'+u({'q':t,'per_page':60})
  v.urls['pm'+str(j)]='https://data.palomar-registry.org/api/v1/results?'+u({'q':t})
  v.urls['oaQ'+str(j)]='https://api.openalex.org/works?'+u({'filter':'title.search:'+t,'per_page':35})
for j,q in enumerate(['"uncommon" AND all:"odd"','"uncommon" AND all:"equations"','"commonness" AND all:"integers"','"Dong" AND all:"Pham" AND all:"Tidor"','"Ramsey multiplicity" AND all:"equations"']):
 v.urls['cross'+str(j)]='https://api.crossref.org/works?'+u({'query.bibliographic':q,'rows':35})
 v.urls['arx'+str(j)]='https://export.arxiv.org/api/query?'+u({'search_query':'all:'+q,'sortBy':'submittedDate','sortOrder':'descending','max_results':100})
(v.f/'sources.json').write_text(json.dumps(v.urls,indent=1))
with ThreadPoolExecutor(5) as ex:list(ex.map(v.get,list(v.urls)))
