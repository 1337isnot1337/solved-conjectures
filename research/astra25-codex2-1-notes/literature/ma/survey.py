import pathlib,json,re,concurrent.futures as cf,subprocess,urllib.parse as u
p=pathlib.Path.cwd();quote=u.quote
req={'zhang':'https://arxiv.org/pdf/2612.08910','zhlex':'https://hexagonmath.org/pdf/2612.00514v1','cht':'https://hexagonmath.org/pdf/2611.01232v1','allu':'https://arxiv.org/pdf/2209.11231','allu2':'https://arxiv.org/pdf/2209.10595','krush':'https://www.mdpi.com/2075-1680/15/3/225','krushpdf':'https://www.mdpi.com/2075-1680/15/3/225/pdf','ma':'https://www.sciencedirect.com/science/article/abs/pii/S0022247X99963783','macr':'https://api.crossref.org/works/10.1006/jmaa.1999.6378','pal':'https://data.palomar-registry.org/api/v1/results?q=Zalcman','hex':'https://hexagonmath.org/api/v1/works?q=Zalcman&per_page=100','arx':'https://export.arxiv.org/api/query?search_query=all:Zalcman&sortBy=submittedDate&sortOrder=descending&max_results=50','ssma':'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1006/jmaa.1999.6378/citations?fields=title,abstract,publicationDate,externalIds&limit=1000','sszh':'https://api.semanticscholar.org/graph/v1/paper/arXiv:2612.08910/citations?fields=title,abstract,publicationDate,externalIds&limit=1000','cr':'https://api.crossref.org/works?query.bibliographic=generalized%20zalcman%20conjecture&rows=100','oam':'https://api.openalex.org/works/https://doi.org/10.1006/jmaa.1999.6378'}
for i,q in enumerate(['"generalized Zalcman"','"Zalcman" AND "Ma"','"Zalcman" AND "univalent"','"Zalcman" AND "off-diagonal"','"10.1006/jmaa.1999.6378"','"Zalcman" AND "coefficients"','"Zalcman" AND "proof"','creators.name:Krushkal AND "Zalcman"','"Zalcman" AND "William"']):req['dc'+str(i)]='https://api.datacite.org/dois?query='+quote(q)+'&page%5Bsize%5D=100'
def one(item):
 f,url=item
 a=subprocess.run(['curl','-LsS','--max-time','40','-o',f,'-w','%{http_code}',url],capture_output=True)
 if a.stdout!=b'200':print(f,a.stdout.decode(),flush=True);return
 blob=pathlib.Path(f).read_bytes()
 if blob.startswith(b'%PDF'):
  import pymupdf
  with pymupdf.open(f,filetype='pdf')as doc:raw='\n'.join(p.get_text() for p in doc)
  pathlib.Path(f+'.txt').write_text(raw); print(f,len(raw),re.sub(r'\s+',' ',raw[:115]),flush=True);return
 raw=blob.decode(errors='ignore')
 try:j=json.loads(raw)
 except:j={}
 if f.startswith('ss'):
  data=[t.get('citingPaper',t)for t in j.get('data',[])]
  pathlib.Path(f+'.abstracts').write_text('\n'.join(str(t.get("title"))+' | '+str(t.get("abstract")) for t in data))
  print(f,len(data),flush=True)
 elif f.startswith('dc'):print(f,j.get('meta',{}).get('total','-'),flush=True)
 else:print(f,len(raw),len(re.findall('Zalcman',raw,re.I)),flush=True)
with cf.ThreadPoolExecutor(3)as ex:list(ex.map(one,req.items()))
res={}
for fn in p.glob('dc?'):
 try:j=json.loads(fn.read_text())
 except:continue
 for d in j.get('data',[]):
  t=d['attributes']['titles'][0]['title']
  if re.search('zalcman|univalent',t,re.I):res[d['id']]=t
pathlib.Path('deposits').write_text('\n'.join(f'{x} {z}'for x,z in sorted(res.items())))
