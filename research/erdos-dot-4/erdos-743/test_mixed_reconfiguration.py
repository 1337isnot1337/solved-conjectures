"""Mix original two-edge swaps and exact batch relabelings on small packs."""
import test_transposition_components as t
from test_common_leaf_exchange import moves as twoedge
from itertools import chain
transpositions=t.moves
print('Two-edge trades plus two-label transpositions',flush=True)
t.moves=lambda P,n: chain(twoedge(P),transpositions(P,n))
t.audit(5)
t.audit(6)
print('Only simultaneous relabelings on three labels',flush=True)
t.moves=lambda P,n: t.trades(P,n,3)
t.audit(5)
