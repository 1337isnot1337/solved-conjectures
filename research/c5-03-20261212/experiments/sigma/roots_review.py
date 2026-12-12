import urllib.request,json
req=lambda u:urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':'ResearchPriorWorkCheck/1.0'}),timeout=18).read()
for a in (148646,115256,254518,73339):
 try:
  s=req(f'https://github.com/lefttosolve2/open-math-agents/pull/{a}.diff')
  open(f'oma-{a}.diff','wb').write(s)
  print(a,len(s))
 except Exception as e:print(e)
