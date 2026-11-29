import sys,re,urllib.request,urllib.parse,time
def q(sq,n=50):
    url="https://export.arxiv.org/api/query?"+urllib.parse.urlencode({'search_query':sq,'max_results':n,'sortBy':'submittedDate','sortOrder':'descending'})
    s=urllib.request.urlopen(url,timeout=40).read().decode()
    tot=re.search(r'<opensearch:totalResults>(\d+)',s).group(1)
    print("=== %s  (total %s)"%(sq,tot))
    for e in re.findall(r'<entry>(.*?)</entry>',s,flags=re.S):
        t=re.search(r'<title>(.*?)</title>',e,flags=re.S).group(1)
        d=re.search(r'<published>(.*?)</published>',e).group(1)[:10]
        i=re.search(r'<id>(.*?)</id>',e).group(1)
        print(d,i.split('/abs/')[-1],' '.join(t.split()))
for sq in sys.argv[1:]:
    try: q(sq)
    except Exception as ex: print("ERR",sq,ex)
    time.sleep(3)
