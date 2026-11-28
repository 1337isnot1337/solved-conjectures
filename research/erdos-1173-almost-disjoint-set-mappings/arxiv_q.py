import re,sys,urllib.request,urllib.parse
q=sys.argv[1]
n=sys.argv[2] if len(sys.argv)>2 else '50'
url='https://export.arxiv.org/api/query?search_query='+urllib.parse.quote(q)+'&max_results='+n+'&sortBy=submittedDate&sortOrder=descending'
s=urllib.request.urlopen(url,timeout=40).read().decode()
m=re.search(r'<opensearch:totalResults[^>]*>(\d+)',s)
print('total',m.group(1) if m else '?')
for e in s.split('<entry>')[1:]:
    t=re.search(r'<title>(.*?)</title>',e,re.S).group(1)
    i=re.search(r'<id>(.*?)</id>',e).group(1)
    p=re.search(r'<published>(.*?)</published>',e).group(1)
    au=re.findall(r'<name>(.*?)</name>',e)
    print(p[:10],i,' '.join(t.split()),'|',', '.join(au[:4]))
