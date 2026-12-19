#!/usr/bin/env python3
"""Initial reproducible venue search for full-scope tree packing. No source builds."""
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

HERE=Path(__file__).resolve().parent
G="https://api.github.com"
D="https://api.datacite.org/dois"
queries=[
  (D, {"query":'"tree packing conjecture"',"page[size]":50}),
  (D, {"query":'"Gyárfás" "Lehel" "packing"',"page[size]":50}),
  (D, {"query":'"packing trees of different order"',"page[size]":50}),
]
for repo in ("the-omega-institute/trureturing","PrincipiaMathOrg/math-solutions",
             "LeeMarshall1113/ai-math-results","google-deepmind/formal-conjectures",
             "lefttosolve2/open-math-agents","1337isnot1337/solved-conjectures"):
    for name in ('"tree packing"','"Erdos743"'):
        queries.append((G+"/search/issues",{"q":f"repo:{repo} {name}","per_page":30}))
queries.extend([(G+"/search/repositories",{"q":x,"per_page":30})
                for x in ('"erdos743"','"tree packing conjecture"')])
def fetch(row):
    endpoint,params=row
    url=endpoint+"?"+urlencode(params)
    out={"url":url}
    try:
        req=Request(url,headers={"User-Agent":"dot4-math-prior-art","Accept":"application/json"})
        with urlopen(req,timeout=12) as r:
            data=json.load(r)
        if endpoint==D:
            out["total"]=data["meta"]["total"]
            out["items"]=[{"id":q["id"],"titles":q["attributes"]["titles"],
                           "url":q["attributes"].get("url"),
                           "date":q["attributes"].get("created")} for q in data["data"]]
        else:
            out["incomplete"]=data["incomplete_results"]
            out["total"]=data["total_count"]
            out["items"]=[{"url":q["html_url"],"title":q.get("title",q.get("full_name"))}
                          for q in data["items"]]
    except Exception as e:
        out["error"]=str(e)
    return out
if __name__=="__main__":
    with ThreadPoolExecutor(max_workers=5) as p:
        rows=list(p.map(fetch,queries))
    (HERE/"initial-results.json").write_text(json.dumps(rows,ensure_ascii=False,indent=2)+"\n")
    for q in rows:
        print(q.get("total"),q.get("error",""),q["url"])
