from pathlib import Path
import re
def out(name,s):
 s=re.sub(r'\$§([^§\n]+)§(?!\$)',lambda m:m.group(0)+'$',s).replace('§',chr(96))
 Path('pkg',name).write_text(s)
def read(name):return Path('earlier',name).read_text()
s=read('PROOF.md')
p=s.index('## How to choose one cell')
q=s.index('## All prefixes')
s=s[:p].replace(r'\lt4',r'\lt3').replace(')=4.',')=3.')+r'''## A period of two unit cells

Begin with a reference law on the whole real line with independent choices in the cells $§[a,a+1)§ for integers $§a§.

* In even cells put one uniform point.
* In odd cells put three independent uniform points with probability $§1/3§ and no points otherwise.

Let $§M§ denote the cell count, and $§(x)_s=x(x-1)\cdots(x-s+1)§. The first moment is one for both parities. The second and third falling factorial moments are both zero in even cells and both two in odd cells.

For $§1\le j\le3§ let $§\rho_j(x_1,\ldots,x_j)§ denote the density of the expected counting measure of ordered tuples of distinct points. On each product of cells it is the product over occupied cells of $§\mathbb E(M)_s§, where $§s§ labelled coordinates lie in that cell. This follows by conditioning on the counts and using independent uniform positions.

If all coordinates lie in distinct cells, the density is one. Otherwise exactly one cell is used at least twice, since the tuple has size at most three. Its parity determines whether the density is zero or two. Consequently, for almost all tuples,

§§§math
 \rho_j(x_1,\ldots,x_j)+\rho_j(x_1+1,\ldots,x_j+1)=2 .
§§§

Fix the differences $§u_i=x_i-x_1§. Integrating the two terms together over $§0\le x_1\lt1§ gives an integral of two over one period of the anchor. Integrating the differences in the prescribed intervals shows that the expected number of qualifying tuples anchored in $§[0,2)§ is

§§§math
 2\prod_{\ell=2}^j |I_\ell|.
§§§

For $§j=1§ the empty product gives the expected number of points in the period. The cancellation is for differences after averaging the anchor. The spatial density before that averaging can be zero on whole products of cells.

## An explicit infinite sequence

Group successive even and odd cells into blocks of length two. For each positive integer $§b§ take the alphabet

§§§math
 \mathcal A_b=\{1,2,3\}\times\{0,\ldots,b-1\}^4.
§§§

A letter $§(c,u_1,u_2,u_3,u_4)§ supplies a point in the even cell at offset $§(u_1+1/5)/b§ from its left endpoint. If $§c=3§ it also supplies three points in the odd cell at offsets $§(u_i+i/5)/b§ for $§i=2,3,4§ from the left endpoint of that cell. The fractional shifts keep all points distinct and strictly inside their cells.

List every word of length $§b§ over this alphabet once, in lexicographic order, and concatenate the list. Its length in blocks is $§P_b=b(3b^4)^b§. Stage $§b§ consists of $§P_{b+1}§ copies of this list. Concatenate stages starting with $§b=1§, assigning letters to successive blocks starting at zero. Sort the points within each block and read from left to right.

Every even cell contains a point, so successive points are at distance strictly below three. For each $§b\ge2§ a word starts with two letters having $§c=1§, with $§u_1=0§ and $§u_1=b-1§ respectively. Their gap is $§3-1/b§. This gives the asserted limsup.

'''+s[q:].replace('cell','block').replace('uniforms on $'+chr(96)+'[0,2)'+chr(96)+'$', 'uniforms in their respective unit cells').replace('the count has the reference law','the two counts have the reference law')
s=s.replace('the anchors by block position','the anchor blocks')
out('PROOF.md',s)
s=read('README.md').replace("less than four","less than three").replace("The bound four","The bound three")
s=s[:s.index("The construction starts")] + r"""Put one point in each even unit interval. Each odd unit interval gets either three points or none, with mean one. Now compare a pair or triple of positions with the same positions shifted by one. At most one interval can contain multiple positions. The shift interchanges the two parities, so the excess of ordered choices for one parity cancels the deficit for the other. An explicit enumeration of finite words turns this calculation into a deterministic sequence that works for all interval tests and every prefix limit.

"""+s[s.index("[Read the construction"):]
out('README.md',s)
out('FINITE-ORDER.md',read('FINITE-ORDER.md').replace("explicit bound four","explicit bound three"))
s=read('REVIEW.md').replace("below four and limsup four","below three and limsup three")
s=s[:s.index('The expected triple count')] + r"""In an odd cell the second and third falling factorial moments both equal $§3\cdot2/3=2§. In an even cell they both vanish. In the two-plus-one split the singly occupied cell contributes a factor one independent of parity. For three distinct cells the full density is one. Shifting all coordinates by one switches parity and preserves every difference. This argument would need modification for two disjoint repeated cells, which first occur at order four. """+s[s.index('The grid construction'):]
s=s.replace('compares all ordered bin counts through order three','compares the two parities of all ordered bin counts through order three')
out("REVIEW.md",s)
s=read('check.py')
p=s.index('        hist =')
q=s.index('        letters += size')
s=s[:p]+'''        hist = {(parity, j): Counter() for parity in (0, 1) for j in range(1, 4)}
        size = 3 * b**4
        for c, *u in product(range(1, 4), *[range(b)] * 4):
            v = [5 * x + i for i, x in enumerate(u, 1)]
            even, odd = v[:1], v[1:] if c == 3 else []
            for parity, points in enumerate((even, odd)):
                require(len(set(points)) == len(points)
                        and all(0 < t < 5 * b for t in points),
                        "coincidence or boundary point")
                for j in range(1, 4):
                    for tup in permutations(points, j):
                        hist[parity, j][tuple(x // 5 for x in tup)] += 1
        for j in range(1, 4):
            for key in product(range(b), repeat=j):
                even = hist[0, j][key] * b**j
                odd = hist[1, j][key] * b**j
                require(even == (size if j == 1 else 0), "even factorial moment")
                require(even + odd == 2 * size, "parity sum")
'''+s[q:]
out("check.py",s)
