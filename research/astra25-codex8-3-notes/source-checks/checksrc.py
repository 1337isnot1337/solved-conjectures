import json, pathlib, re
from pypdf import PdfReader
for t in ['158','769']:
 p=pathlib.Path('src'+t)
 print('problem',t,flush=True)
 for f in ['dc0','dc1','dc2','dc3','dc4','sem','extra2','hex0','hex1','recent']:
    try:
        d=json.loads((p/f).read_text())
        if f=='recent': print(f,[(a['id'],a['body'][:104]) for a in d[-2:]]);continue
        l=d.get('data',[])
        if f.startswith('dc'): print(f,len(l),[x['attributes']['titles'][0]['title'][:45] for x in l[:3]])
        elif f in ('sem','extra2'):
            c=[a['citingPaper'] for a in l]
            print(f,len(c),[a['title'][:51] for a in c[:6]])
            (p/(f+'-citations')).write_text('\n'.join(a['title']+' '+(a.get('abstract') or '') for a in c))
        else: print(f,len(l))
    except Exception as e: print(f,str(e)[:46])
 for x in ['extra0','extra1']:
    try:
        d=PdfReader(p/x);a='\n'.join(r.extract_text() for r in d.pages);(p/(x+'.txt')).write_text(a)
        terms=['Problem 9','B2[2]','infinite','prime','n+1 is prime']
        print(x,len(a),[a[max(0,r-21):r+62] for r in [a.lower().rfind(s.lower()) for s in terms] if r>0][:3])
    except Exception as e: print(x,str(e)[:60])
