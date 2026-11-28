import sys,json,urllib.request,urllib.parse,time
for qq in sys.argv[1:]:
    url="https://api.semanticscholar.org/graph/v1/paper/search?"+urllib.parse.urlencode({'query':qq,'limit':25,'fields':'title,year,externalIds,venue,publicationDate'})
    try:
        d=json.load(urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'research-client'}),timeout=40))
        print("=== %s (total %s)"%(qq,d.get('total')))
        for p in d.get('data',[]):
            ex=p.get('externalIds') or {}
            print(p.get('year'),p.get('publicationDate'),ex.get('ArXiv',''),ex.get('DOI',''),'|',p.get('title'))
    except Exception as e:
        print("ERR",qq,e)
    time.sleep(4)
