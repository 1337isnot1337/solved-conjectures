import re,json,glob,html,os
def clean(s):return ' '.join(html.unescape(re.sub(r'<[^>]*>',' ',re.sub(r'<(script|style).*?</\1>',' ',s,flags=re.DOTALL))).split())
r=re.compile(r'(?:197\b|3.permut|two.set permutation|monotone (?:three|3)|3.free permutations?|Geneson|Kasel|(?=.*permut)(?=.*(?:[Pp]rogression|Erd[oő]s|arithmetic subsequenc)))',re.I)
seen=set()
for f in glob.glob('dc*')+['extra','dval']:
 try:d=json.load(open(f))
 except: continue
 for a in d['data']:
  at=a['attributes'];t=at['titles'][0]['title']
  if t not in seen and r.search(t) and re.search('permut|progression|Erd[oő]s|3-AP',t,re.I):
   seen.add(t);print(at['created'][:10],a['id'],t[:113])
for f in glob.glob('hex[0-9]*')+glob.glob('pal*')+['s2ref']:
 try:d=json.load(open(f))
 except:continue
 for a in d.get('entries',d.get('works',d.get('data',[]))):
  z=a.get('citingPaper',a);t=str(z.get('title') or '')[:230];b=str(z.get('abstract') or '')
  if t not in seen and (r.search(t+' '+b) or f=='s2ref'):
   seen.add(t);print(f,t[:98],(z.get('identifier') or ''),b[:130] if f=='s2ref' and r.search(t+' '+b) else '')
for f in ['statement','forum','proofs','crab','ad','ep','gcl','cio','prv0','prv1','prv2','prv3','Alex-lop','Galuisss','Wkasel','vibemathing','proofnet','aixiv','fc','openai','mathdis']:
 if not os.path.exists(f):continue
 s=clean(open(f).read());open(f+'.txt','w').write(s)
 print(f,' '.join(i.group() for i in re.finditer(r'.{0,65}(?:Geneson|Kasel|3-permutable|two-set permutation|197\b|bounded lag|solved|open|pending|disproof).{0,89}',s,re.I))[:340])
