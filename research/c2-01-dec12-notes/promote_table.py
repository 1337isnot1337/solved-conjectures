"""Print the updated README for the Kitaev promotion, starting from current main.
Run from the root on a clean pre-promotion base. Review the output before use.
"""
import sys

sys.path.insert(0, 'scripts')
from check_readme_verification import parse_results, cells

slug = 'kitaev-word-representation'
title = 'Kitaev’s half-order bound for word-representable graphs'
source = sys.stdin.read()
original = parse_results(source)
assert all(name != slug for _, name, _ in original)
table = source.partition('\n## Results\n')[2].strip().split('\n\n')[0]
headers = table.splitlines()[:2]
rows = [cells(line) for line in table.splitlines()[2:]]
items = [(row[i], row[i+1]) for i in (0, 2) for row in rows if row[i]]
i = next(j for j, (_, name, _) in enumerate(original)
         if name == 'clique-free-correspondence-packing')
tier = original[i][0]
assert original[i+1][:2] == (tier, 'unavoidable-hypergraphs')
items.insert(i+1, (f'**{tier}.** [{title}](results/{slug}/)', '⬜'))
for j, (label, emoji) in enumerate(items):
    k = int(label.split('**')[1][:-1])
    if k > tier:
        items[j] = (label.replace(f'**{k}.**', f'**{k+1}.**', 1), emoji)
half = (len(items)+1)//2
if len(items) % 2:
    items.append(('', ''))
result = '\n'.join(headers + ['| '+' | '.join(left+right)+' |'
                              for left, right in zip(items[:half], items[half:])])
partial, = [line for line in source.splitlines(True)
            if line.startswith('- [Kitaev’s half-order question for word-representable graphs]')]
out = source.replace(table, result).replace(partial, '')
expected = [(k+(k > tier), name, emoji) for k, name, emoji in original]
expected.insert(i+1, (tier, slug, '⬜'))
assert parse_results(out) == expected
sys.stdout.write(out)
