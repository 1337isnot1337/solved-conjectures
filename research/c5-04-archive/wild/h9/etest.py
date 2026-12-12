from pathlib import Path
wd='results/wild-number-complete-graphs'
ext='https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37#results-by-graph-size'
orig='[Theorem 3.23](https://arxiv.org/html/2610.22142v1#S3)'
remaining='15, 21, 22, 27, 28, 33, 34, 39 and 40'
names='19, 20, 25, 26, 31, 32, 37, 38, 43, 44, 45, 46, 51 and 52'
label=('at orders 37, 38 and n ≥ 41','with nine orders remaining')
def edit(file, *args):
 p=Path(file)
 s=p.read_text()
 for a,b in args:
  assert s.count(a)==1,(file,a,s.count(a))
  s=s.replace(a,b)
 p.write_text(s)
def line(file,start):
 lines=[s for s in Path(file).read_text().splitlines() if s.startswith(start)]
 assert len(lines)==1,(file,start)
 return lines[0]
def replace_line(file,start,txt):
 edit(file,(line(file,start),txt))
replace_line('README.md','- [Wild number of complete graphs]',f"""- [Wild number of complete graphs]({wd}/). The [subdivision proof]({wd}/subdivision/) settles 19–20, 25–26, 31–32 and 45–46. Separate proofs cover [37–38]({wd}/order-37/), [43–44]({wd}/order-43/) and [51–52]({wd}/order-51/). Together with {orig} and [Boruszewski's results]({ext}), these cover every order except {remaining}. The earlier written proof here covers every $n\\ge155$. [External results](https://github.com/1337isnot1337/solved-conjectures/pull/1102).""")
replace_line('CONTENTS.md','- **Wild-number conjecture for complete graphs.',r"""- **Wild-number conjecture for complete graphs.** For every minimum proper edge colouring of $K_n$, the wild number equals $\lfloor4\lceil n/2\rceil/3\rfloor$ at every $n\ge3$ except possibly """+remaining+f""". [Eight subdivision cases]({wd}/subdivision/) · [37–38]({wd}/order-37/) · [43–44]({wd}/order-43/) · [51–52]({wd}/order-51/) · [Prior results]({ext}) · [Proofs and exact checks]({wd}/) · [External follow-up](https://github.com/1337isnot1337/solved-conjectures/pull/1102).""")
start='The [wild-number proofs]'
keep=line('CONTENTS.md',start).split('The [seven-point calculation]')[1]
replace_line('CONTENTS.md',start,f"""The [wild-number proofs]({wd}/) establish Conjecture 6.1 at orders {names} and for `n >= 155`. The [subdivision argument]({wd}/subdivision/) gives uniform success probabilities above 1/2,000, 1/400, 1/130 and 1/20,000 at 19, 25, 31 and 45 respectively. Together with {orig} and [Boruszewski's results]({ext}), these leave only {remaining}. The [seven-point calculation]"""+keep)
edit('HISTORY.md',('Wild numbers at orders 37, 38, 43, 44, 45, 46, 51 and 52','Wild numbers at fourteen further orders'))
start='The [subdivision theorem]('+wd
keep=line('HISTORY.md',start).split('The [order-51 certificate]')[1]
replace_line('HISTORY.md',start,f"""The [subdivision theorem]({wd}/subdivision/) gives wild numbers 13 at 19 and 20, 17 at 25 and 26, 21 at 31 and 32, and 30 at 45 and 46. Its [rational certificates]({wd}/subdivision/audit.md) couple up to seven distinguished sets and cover 1,005 cycle types. The [order-51 certificate]"""+keep.replace('these cases give the conjectured value for every order from 41.',f'these cases give the conjectured value for every order from 41 and leave only {remaining}.'))
edit('docs/lean-status.md',label,('[Orders 45 and 46](../'+wd+'/order-45/)', '[Orders 19–20, 25–26, 31–32 and 45–46](../'+wd+'/subdivision/)'), ('../'+wd+'/order-45/verify_45.py','../'+wd+'/subdivision/verify.py'))
edit('scripts/build_site.py',label)
edit('docs/verification.md', ('## Wild number of complete graphs at orders 45 and 46','## Wild number of complete graphs at orders 19–20, 25–26, 31–32 and 45–46'), ('python3 '+wd+'/order-45/verify_45.py wild-number','python3 '+wd+'/subdivision/verify.py wild-number'))
replace_line('docs/verification.md','The [checker](../'+wd+'/order-45/',f"""The [checker](../{wd}/subdivision/verify.py) rebuilds the identities, inequalities and Gram matrices in [four certificates](../{wd}/subdivision/audit.md#certificates). It covers 1,005 cycle types and 1,288 counts. See the [proof](../{wd}/subdivision/) and [audit](../{wd}/subdivision/audit.md) for the pinned revision, exact margins, attribution and checks. No optimizer is needed.""")
edit('.github/workflows/verify.yml',('Check the subdivision bound for wild numbers at orders 45 and 46','Check the four wild-number subdivision certificates'),(wd+'/order-45/verify_45.py',wd+'/subdivision/verify.py'))
main=wd+'/README.md'
edit(main,label,('[Orders 45 and 46](order-45/) · [Order-45 audit](order-45/audit.md)','[Eight subdivision cases](subdivision/) · [Certificate audit](subdivision/audit.md)'))
replace_line(main,'**Partial result.**',f"""**Partial result.** The proofs here establish Conjecture 6.1 of Dawkins, Nappo, Tong and Zimbizi at orders {names}. Together with {orig} of the original paper and [earlier results]({ext}), they cover every order from 41 on. The remaining orders are **{remaining}**.""")
old=line(main,'**Orders 45 and 46.**')
edit(main,(old+'\n\n',''),('**Orders 37 and 38.**',"""**Orders 19–20, 25–26, 31–32 and 45–46.** The sharp values are 13, 17, 21 and 30 respectively. The [proof](subdivision/) relates [successive subdivisions](subdivision/subdivision.md). It bounds the uniform success probabilities at the four odd orders below by 1/2,000, 1/400, 1/130 and 1/20,000 respectively. The [checker](subdivision/verify.py) uses exact rational arithmetic on 1,005 cycle types. This computer-assisted proof has no independent review. See the [audit](subdivision/audit.md).

**Orders 37 and 38.**"""))
edit(main,("gives orders 41 and 42, orders 47 through 50 and every order from 53 on.", "gives 13 and 14, 16 through 18, 23 and 24, 29 and 30, 35 and 36, 41 and 42, 47 through 50 and every order from 53 on."),("The proofs here fill 43 through 46 and 51 through 52.", "The paper covers 3 through 12. The proofs here fill the seven pairs of consecutive orders listed above."))
