import json,re
ss=json.load(open("ss2.json"))
for i,(k,t) in enumerate(ss.items()):
 if not t['abstract']:continue
 a=re.sub(r'\s+', ' ',re.sub(r'<[^>]+>|xmlns:.+?"/', '', t['abstract']))
 q=re.split(r'(?<=[.!?]) ',a)
 w=lambda x:len(re.findall(r'non[- ]?pisot|universal|gaps?|strongly|dense|increasing|spectr|limsup|non-integer|separation|we prove|our main|expansion|discrete|orbit',x,re.I))
 r=[x for x in q if w(x)>0]
 print(i, (' '.join(r) if r else q[-1])[:275])
