import os,re,subprocess as sp,sys,html,json
from pathlib import Path
targets={'pub':('767b8dd28','triangle-free-correspondence-packing','',10),'pubclique':('b288fee38','clique-free-correspondence-packing','',9),'pubpc':('bbfb183a0','proper-conflict-free-coloring','',11),'pubrand':('a8c7f40c4','proper-conflict-free-coloring','random',11),'pubstrong':('491c17a1f','strong-colorability','',-1),'pub616':('94dd69475','erdos-616-local-transversals','',-1),'pub644':('0db5a1ad4','erdos-local-transversals','fixed-seven',-1)}
def g(*args):return sp.check_output(['git',*args],text=True).strip()
S=Path(os.environ['WORK'])
T=Path.cwd().name
old,slug,sub,pos=targets[T]
L=Path('results',slug)
H=g('rev-parse','HEAD')
base='830dca49cbc4ed0c1908702b8ac194e28962661e'
D=S/('validation-'+g('rev-parse','--short','HEAD'))
stages="diff readme docs github verify testsite build site".split()
if T in ['pubpc','pubrand']:stages+=['lists']
if T=='pubrand':stages+=['random']
if T=='pub644':stages+=['large','growing']
assert base in (D/'version').read_text() and H in (D/'version').read_text()
for c in stages:assert (D/(c+'.rc')).read_text().strip()=='0',(c,(D/(c+'.log')).read_text()[-220:])
site=Path('_site',L,sub)
m=json.loads(Path('_site/build-manifest.json').read_text())
assert m['source_commit']==H and not m['source_dirty']
match=[(i,v) for i,v in enumerate(m['results'],1) if v['slug']==slug]
assert len(match)==1 and (pos<0 or match[0][0]==pos),match
assert g('rev-parse','HEAD:'+str(L))==g('rev-parse',old+':'+str(L)) or T=='pub644'
raws=list((S/('validation-'+old)/'views').glob('*.html'))
assert len(raws)==len(list((L/sub).glob('*.md')))+int(bool(sub)),(T,len(raws))
tot=0
for f in raws:
 dest=site.parent if f.stem=='PARENT' else (site if f.stem=='README' else site/f.stem.lower())
 txt=(dest/'index.html').read_text()
 pat=r'<math-renderer[^>]*>([\s\S]*?)</math-renderer>'
 raw=[html.unescape(html.unescape(x)).strip(chr(36)).strip() for x in re.findall(pat,f.read_text())]
 math=[html.unescape(x).strip() for x in re.findall(r'<annotation encoding="application/x-tex">([\s\S]*?)</annotation>',txt)]
 raw=[re.sub(r'\\tag\{([0-9]+)\}',r'\\qquad(\\text{\1})',x) for x in raw]
 raw=[re.sub(r'\\rm ([a-z]+)\}',r'\\mathrm{\1}}',x) for x in raw]
 assert raw==math,(f,len(raw),len(math),[(x,y) for x,y in zip(raw,math) if x!=y][:1])
 tot+=len(math)
assert not g("status","--porcelain")
print(T,H,len(raws),tot,'position',match[0][0],match[0][1].get('rank'),match[0][1].get('status'))
def nums(f):return re.findall(r'\d+',(D/(f+'.log')).read_text())
data=[H,len(raws),tot,*nums('site')[:4],nums('docs')[-1],nums('github')[0],nums('testsite')[0]]
print(json.dumps(data))
assert len(data)==10
Path(os.environ['LOGS'],T+'-audit.json').write_text(json.dumps(data))
