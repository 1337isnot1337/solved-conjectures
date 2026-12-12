from prior import *
import re,html
for key in ('mtjournal','mtpage','apndb','openai','wo','later','aixiv','arxiv85','vg'):
 text=html.unescape(re.sub('<[^>]*>', ' ',(b/key).read_text(errors='replace')));text=' '.join(text.split())
 hits=list(re.finditer('Hamming distance|Open Problem 8\.5|distance.*?tight|[Mm]ihaila|2509.02280|between APN|\bAPN\b' if key!='mtjournal' else 'Open Problem (8[ .]*)?5|lower bounds (in|on the distances)',text,re.I))
 print(key,len(hits),[text[max(0,h.start()-17):h.start()+96] for h in hits[-2:]])
for i in range(5):
 a=json.loads((b/('mtpal'+str(i))).read_text());print(i,len(a.get('entries',[])),[(x.get('title')or'')[:50]for x in a.get('entries',[])][:4])
