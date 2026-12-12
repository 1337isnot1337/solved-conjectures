from pathlib import Path
def replace(path,*pairs):
    p=Path(path)
    s=p.read_text()
    for a,b in pairs:
        assert s.count(a)==1,(p,a,s.count(a))
        s=s.replace(a,b)
    p.write_text(s)
wd='results/wild-number-complete-graphs'
title=('37, 38, 43, 44 and n ≥ 47','37, 38 and n ≥ 41')
replace('README.md',
  ('The [nine-point argument]('+wd+'/order-51/)', 'The [subdivision argument]('+wd+'/order-45/) gives 30 at orders 45 and 46. The [nine-point argument]('+wd+'/order-51/)'),
  ('the formula now holds at every order from 47 onward','the formula now holds at every order from 41 onward'),
  ('and continuation material; the conjecture remains open for 13 ≤ n ≤ 154.', 'and continuation material in [PR #245](https://github.com/1337isnot1337/solved-conjectures/pull/245). The conjecture remains open at some orders below 41.'))
replace('CONTENTS.md',
  ('37, 38, 43 and 44 and for every $n\\ge47$','37 and 38 and for every $n\\ge41$'),
  ('[Order-51 proof]('+wd+'/order-51/)', '[Order-45 proof]('+wd+'/order-45/) · [Order-51 proof]('+wd+'/order-51/)'),
  ('[Other orders from 47]', '[Other orders from 41]'),
  ('37, 38, 43, 44, 51 and 52 and for `n >= 155`. The [order-51 argument]('+wd+'/order-51/) completes the range from order 47',
   '37, 38, 43, 44, 45, 46, 51 and 52 and for `n >= 155`. The [order-45 argument]('+wd+'/order-45/) gives a uniform success probability above 1/20,000. This and the [order-51 argument]('+wd+'/order-51/) complete the range from order 41'))
replace('HISTORY.md',
  ('Wild numbers at orders 37, 38, 43, 44, 51 and 52', 'Wild numbers at orders 37, 38, 43, 44, 45, 46, 51 and 52'),
  ('The [order-51 certificate]('+wd+'/order-51/)', '\n\nThe [subdivision theorem]('+wd+'/order-45/) proves the sharp value 30 at orders 45 and 46. Its [rational certificate]('+wd+'/order-45/audit.md) couples seven levels and gives more than one successful partition in 20,000 at order 45. The [order-51 certificate]('+wd+'/order-51/)'),
  ('Boruszewski\'s earlier methods. \n\n', 'Boruszewski\'s earlier methods.\n\n'),
  ('this gives the conjectured value for every order from 47. Both contributions extend the existing partial result.', 'these cases give the conjectured value for every order from 41. The new cases extend the existing partial result. They have exact checks and no independent review or Lean verification.'))
replace('docs/lean-status.md',title,
  ('[Orders 51 and 52](../'+wd+'/order-51/)', '[Orders 45 and 46](../'+wd+'/order-45/) have a computer-assisted proof with a [rational checker](../'+wd+'/order-45/verify_45.py) and no independent review. [Orders 51 and 52](../'+wd+'/order-51/)'),
  ('cover the other orders from 47 on.', 'cover the other orders from 41 on.'))
replace('scripts/build_site.py',title)
replace('docs/verification.md',
  ('The three wild-number checks below','The four wild-number checks below'),
  ('## Wild number of complete graphs at orders 51 and 52','''## Wild number of complete graphs at orders 45 and 46

Use Python 3.12+, Git and tar. With the clone above, run

```sh
python3 results/wild-number-complete-graphs/order-45/verify_45.py wild-number
```

The [checker](../results/wild-number-complete-graphs/order-45/verify_45.py) rebuilds 51 identities, 1,632 inequalities and 135 Gram matrices from the [rational data](../results/wild-number-complete-graphs/order-45/prices24.json.gz). It checks all 792 cycle types and 661 counts, with a minimum gap of 9,282,160,380 units of 10^−12. See the [proof](../results/wild-number-complete-graphs/order-45/) and [audit](../results/wild-number-complete-graphs/order-45/audit.md) for the pinned revision, attribution and checks. No optimizer is needed.

## Wild number of complete graphs at orders 51 and 52'''))
replace('.github/workflows/verify.yml',
  ('      - name: Check wild numbers at orders 51 and 52', '''      - name: Check the subdivision bound for wild numbers at orders 45 and 46
        run: python3 results/wild-number-complete-graphs/order-45/verify_45.py "$RUNNER_TEMP/wild-number"
      - name: Check wild numbers at orders 51 and 52'''))
replace(wd+'/README.md',title,
  ('[Orders 51 and 52](order-51/)', '[Orders 45 and 46](order-45/) · [Order-45 audit](order-45/audit.md) · [Orders 51 and 52](order-51/)'),
  ('at orders 37, 38, 43 and 44 and, combining', 'at orders 37 and 38 and, combining'),
  ('for every `n >= 47`.', 'for every `n >= 41`.'),
  ('**Orders 51 and 52.**','''**Orders 45 and 46.** Every minimum proper colouring has wild number 30. At order 45 more than one in 20,000 partitions into fifteen triples passes. The [proof](order-45/) relates [seven levels of subdivision](order-45/subdivision.md). The [checker](order-45/verify_45.py) uses exact rational arithmetic on 792 cycle types. This computer-assisted proof has no independent review. See the [audit](order-45/audit.md).

**Orders 51 and 52.**'''),
  ('gives orders 47 through 50 and every order from 53 on. The new argument fills the gap at 51 and 52. It uses the same project\'s frame and cycle estimates, including work credited there to `joint_wild`.'.replace("\\'","'"),
   'gives orders 41 and 42, orders 47 through 50 and every order from 53 on. In particular its [marked component argument](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/marked-components.md) covers 41 and its theorem for multiples of six covers 42 and 48. The proofs here fill 43 through 46 and 51 through 52. They use that project’s frame and cycle estimates, including work credited there to `joint_wild`.'))
