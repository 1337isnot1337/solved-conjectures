# Erdős–Gyárfás conjecture: contracting the bridge in the prescribed-pair test

**Status:** partial structural comparison, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Continues the [prescribed-pair](PRESCRIBED-PORT-PAIR.md) and [four-port bridge](UNMARKED-BRIDGE-PORTS.md) results.

Let $`F`$ be the bipartite spanning-tie graph of order $`h`$ with three same-color degree-two ports. The unmarked graph $`U`$ has a nontrivial bridge $`e`$ in the case considered here. In $`F`$ the corresponding split has four connectors: $`e`$ of length one and three paths of length two, one through each port. Their endpoints on either shore are distinct. Write $`\mathcal D=\{4,8,\ldots\}`$.

For any two prescribed distinct ports $`i,j`$, either there is an exact-pair cycle (a simple cycle of length in $`\mathcal D+2`$ using $`i,j`$ but not the remaining port), or both of the following hold:
- there is a simple cycle of length in $`\mathcal D+2`$ through $`e`$ and **exactly one** of $`i,j`$, using no other port;
- there is a simple cycle of length in $`\mathcal D+2`$ through $`e`$ and **all three** ports.

In particular, if no cycle of length in $`\mathcal D+2`$ through $`e`$ uses just one port, every prescribed pair occurs exactly. More generally the set of ports supporting such a bridge-and-one-port cycle meets every pair that fails the exact-pair test.

## With bridge contraction

Suppress precisely the prescribed ports $`i,j`$, shortening their connectors to one edge each, and contract the bridge $`e`$. The resulting graph is simple: suppression is simple by the distinct boundary endpoints; the endpoints of $`e`$ had no common neighbor after suppression because the only edges across the split are the four distinct connectors. The merged vertex is of degree four. The sole degree-two vertex is the third port. By [Ducoffe–Dumitru's duplication](https://arxiv.org/html/2609.28594v1), the resulting graph of order $`h-3`$ has a dyadic cycle, since the doubled order is at most $`2(h-3)-1<2h-1`$.

For the selected simple cycle, view the contracted bridge as **active** exactly when its two incident cycle edges lift to opposite shores. Lifting an inactive contraction does not add an edge or a vertex of the other shore. Let $`b`$ be the indicator of active bridge use; let $`m`$ be the number of suppressed connectors used (zero, one, or two); and let $`u`$ indicate use of the unsuppressed port connector. The cycle crosses between its shores an even number of times, so $`b+m+u`$ is even. Upon expansion to $`F`$, each active bridge or suppressed connector adds one to its length; each unsuppressed connector already has its original length. Since the comparison cycle is dyadic and every cycle in $`F`$ is even, $`b+m`$ must also be even. The expansion is simple: connectors are vertex-disjoint from one another and from shore interiors apart from their distinct endpoints, and splitting the merged bridge vertex uses at most one occurrence of each endpoint. Subtracting the two parity relations gives $`u=0`$. If $`b+m=0`$ the comparison cycle is unmodified in $`F`$, impossible. Thus $`b+m=2`$. Either $`m=2,b=0`$, giving the exact pair, or $`m=1,b=1`$, giving the bridge-and-one-port alternative of the stated length.

## Without bridge contraction

Now suppress just $`i,j`$ and leave the bridge. This graph has order $`h-2`$ with one defect, so strict duplication again forces a dyadic cycle. Its expansion must add an even nonzero number of edges, hence it uses both suppressed connectors. If it omits the third port, this gives the exact pair. If it uses the third port, the expanded cycle must also use the bridge, since three port connectors cross the split and the total number of crossings must be even. Its expanded length is in $`\mathcal D+2`$, proving the second consequence when the exact pair is absent.

This ties the two obstruction cycles to the same prescribed pair, but does not match their underlying dyadic exponents or give a way to splice them into a dyadic simple cycle. The proof uses minimum order and one-defect doubling in the unrestricted comparison class. I screened the related suppression literature and did not verify an identical bridge-contraction test. No priority claim.
