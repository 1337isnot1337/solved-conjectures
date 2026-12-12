import glob,json,re,pypdf
for f in glob.glob("dc?"):
 a=json.load(open(f)); title=[(i['id'],t['title'][:118]) for i in a['data'] for t in i['attributes']['titles'] if re.search(r'random cayley.sum |sparse random cayley|random sumsets|cover.{0,30}sumset|independence.{0,30}cayley|cayley.{0,20}independence|optimal covering|shatter.{0,20}sumset',t['title'],re.I)]
 print(f,a['meta']['total'],title[:9])
for f in glob.glob('pc?'):print(f,[i['citingPaper']['title'] for i in json.load(open(f)).get('data',[])][:14])
for f in glob.glob('pal?')+glob.glob('aix?')+['arx','auth2','forum','pro','aday']:
 s=open(f).read();print(f,[s[max(m.start()-28,0):m.end()+35] for m in re.finditer('2509.02561|random sumsets|covering.{0,8}sumset|sumset.{0,14}cover|sparse random Cayley',s,re.I)][:3])
for f in ['a0','a1','a2','a3','a4']:print(f,json.load(open(f)).get('title'),json.load(open(f)).get('cited_by_count'))
for f in ['authpdf','px0','px1','px2','px3','px4']:
 p=pypdf.PdfReader(f);open(f+'.txt','w').write('\n'.join(x.extract_text() for x in p.pages))
