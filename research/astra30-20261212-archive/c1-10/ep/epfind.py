import re,json,os,sys,html
import xml.etree.ElementTree as ET
from pathlib import Path as P
items={}
for f in sorted(P().glob('ss?')):
 for x in json.loads(f.read_text()).get('data',[]):
  e=x['citingPaper']; items[e['title']] = ('ss',e.get('abstract') or '')
for f in sorted(P().glob('dc?')):
 for x in json.loads(f.read_text()).get('data',[]):
  e=x['attributes']; items[e['titles'][0]['title']] = (x['id'],str(e.get('descriptions') or ''))
for f in sorted(P().glob('ax?')):
 for x in json.loads(f.read_text()).get('papers',[]):
  items[x['title']] = (x['aixiv_id'],str(x.get('abstract') or ''))
for x in ET.parse('ar').getroot().findall('{*}entry'):
 items[x.find('{*}title').text] = (x.find('{*}id').text.split('/')[-1],x.find('{*}summary').text)
P('abstracts.json').write_text(json.dumps(items))
for t,(k,s) in items.items():
 if re.search(r'(?:arithmetic|progression|infinite|Roth|vector|coloring|colouring|sequence|Erd.s)',t,re.I) and re.search(r'discrep|arithmet|erd.s.?(?:problem)?\s?#?177\b',t+s,re.I) or re.search('common difference|Erd.s.?(?:problem)?\\s?#?177\\b|Korsky',s,re.I):print(k,t.replace('\n',' ')[:98])
print('all',len(items))
for f in ['oma','omr','oaim','eda','disc','aix','js']+[f'pa{i}' for i in range(8)]:
 a=P(f).read_text()
 x=re.findall(r'.{0,28}(?:[Ee]rd[oöő]s.(?:problem.)?#?177\b|Korsky|2612[.]00414|discrepancy of arithmetic progressions|Arithmetic progression discrepancy|JSP-000172).{0,95}',a,re.I)
 if x:print(f,len(x),[str(v)[:90] for v in x[:3]])
