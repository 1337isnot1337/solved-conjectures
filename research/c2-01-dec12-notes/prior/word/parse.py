import glob,json,re,pypdf,logging
logging.disable(logging.WARNING)
pat=r'(?i)word.?represent|represent(ation)? numbers?|semi.?transiti|crown graphs|uniform representation'
alltitles={}
for f in sorted(glob.glob("dc?")):
 a=json.load(open(f))
 for i in a['data']:
  for t in i['attributes']['titles']:
   alltitles[i['id']]=t['title']
 print(f,a['meta']['total'])
print('dc new',[(id,t[:79])for id,t in alltitles.items() if not 'arxiv' in id or re.search('arxiv.26',id) if re.search(pat,t)][:30])
seen={}
for f in glob.glob('pc?')+glob.glob('c?'):
 try:ds=json.load(open(f))['data']
 except: continue
 for c in ds:
  p=c['citingPaper'];seen[p.get('title','')]=p.get('abstract') or ''
print('citations',len(seen))
for t,a in seen.items():
 if re.search('(?i)represent(ation)? number|semi.?transitive|floor.{0,12}n/2|Kitaev.{0,39}conjecture|crown graphs|word.?representation of graph',t+' '+a):
  print('citing',t[:112])
open('citefull','w').write('\n'.join(t+' '+a for t,a in seen.items()))
for f in glob.glob('pal?')+glob.glob('aix?')+glob.glob('hex?')+['kit3','omega','ll','kr','fc']:
 s=open(f).read();print(f,[s[max(m.start()-23,0):m.end()+28]for m in re.finditer(pat,s)][:1])
for f in ['agk','hefty','px0','px1','px2','px3']:
 try:p=pypdf.PdfReader(f)
 except:continue
 open(f+'.txt','w').write('\n'.join(x.extract_text() for x in p.pages))
