from pathlib import Path as P
from glob import glob
import re,json,xml.etree.ElementTree as E
m=re.compile(r'dichromatic|dicolou?r|neumann.?lara|acyclic colou?r|chromatic.*orientation|orientation.*chromatic|erd.s\D{0,12}0?761\b|problem\W*0?761\b|2603\.01020|373385',re.I|re.S)
def out(p,t,l='',a=''):
 if type(t)!=str:t=str(t)
 if type(a)!=str:a=str(a)
 if m.search(t+' '+a):
  k=t[:140]+' '+str(l)
  if k not in seen:print(p,k[:255]);seen.add(k)
seen=set()
for p in glob('pa[0-9]*')+glob('hx[0-9]*')+glob('dc[0-9]*'):
 try:
  z=json.loads(P(p).read_text())
  for rec in z.get('entries',z.get('works',z.get('data',[]))):
   q=rec.get('attributes',rec)
   out(p,q.get('title',q.get('titles','')),q.get('doi',q.get('id')),q.get('descriptions',q.get('abstract','')))
 except Exception as e:print('err',p,str(e))
for rec in json.load(open('cross'))['message']['items']:out('cross',rec.get('title'),rec.get('DOI'),rec.get('abstract',''))
for i in E.parse('arxiv').getroot().findall('{*}entry'):out('arxiv',i.find('{*}title').text.replace('\n',' '),i.find('{*}id').text,i.find('{*}summary').text)
for i in json.load(open('ss2'))['data']:
 q=i['citingPaper']
 print('citation',q['title'],str(q.get('abstract') or '')[:125])
for p in ('omega','om','disco','oeis','../src842/releases'):
 t=P(p).read_text()
 r=re.compile(r'dichromatic|dicolou?r|neumann.?lara|erd.s\D{0,12}0?761\b|problem\W*0?761\b|2603\.01020|373385',re.I)
 for h in list(r.finditer(t))[:6]:print(p,t[max(h.start()-50,0):h.end()+60].replace('\n',' '))
for k in ['q1','q2','q5','q6','q10','q11','q12','q13','q14']:
 a=json.load(open('gitq'))['data'][k]
 for x in a['nodes']:
  if x.get('url'):out('gh',x['title'],x['url'])
  else:print('repo',x['nameWithOwner'])
