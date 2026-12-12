import os,json,subprocess as sp,re,glob
pat=re.compile(r"(?:Erd[oő]s[^\d]{0,9}0?197\b|Erd[oő]s[^\d]{0,9}0?197_|problem.?0?197\b|/197[.](?:lean|md)|two.set.permutation|3.permutable|3.free.permutation|2609[.]02939|2608[.]12604)",re.I)
for f in sorted(glob.glob('../registry-*.json'))+glob.glob('../apn/*_recursive_1'):
 try:g=json.load(open(f));t=g['tree']
 except:continue
 m=[a['path'] for a in t if pat.search(a['path'])]
 print(os.path.basename(f),len(t),g.get('truncated'),len(m),m[:3])
for f in ['../apn/lee','../apn/oma']:
 s=open(f).read()
 print(f,len(s),[x.group()[:100] for x in re.finditer(r'.{0,30}(?:Erdos197|two.set.permutation|3.permutable).{0,42}',s,re.I)][:7])
