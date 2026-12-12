# A forced cycle in a majority coloring repair rule

[Issue and original calculation](https://github.com/1337isnot1337/solved-conjectures/issues/1762#issuecomment-7653015171) · [Checker](M/cycle.py)

In a 5-in, 5-out regular digraph take a maximum 3-cut, counting all arcs. A bad vertex has exactly three incident monochromatic arcs, all outgoing, since moving it to either other color cannot help the cut. The incident counts are 3, 3, 4 in some order. There is one other color with count three. Moving the bad vertex to it preserves optimality and fixes this vertex. The following regular tournament shows that repeatedly making this move can cycle, even with only one violation.

Take a directed triangle on 0, 1, 2 in that order. Use sets D and C of four vertices each, indexed from 0 to 3. In each set orient the cyclic 4-cycle in order and the diagonals from 0 to 2 and 1 to 3. All triangle points beat D and lose to C. Orient D to C except that C2 beats D0 and C3 beats D1. Every vertex has five wins.

Color D by 0011 and C by 2222. Start the triangle at 001. The sizes 4, 3, 4 maximize the cut of a tournament of order 11. The sole violation is the triangle point beating the other point in the doubled color. The unique cut-preserving change at this point gives the cycle

`001 → 101 → 100 → 110 → 010 → 011 → 001`.

For a valid coloring use 012 on the triangle, 0011 on D and 0122 on C. I checked the degrees, arcs, six forced moves and valid coloring directly on homelab. This is an obstruction to the repair rule only. Regular tournaments already fall under the result in this thread.

I also tried mixing balanced group sizes in median orders and a stronger two-color formulation where the violating set must itself be majority-stable. I did not establish a universal bound by these methods. The small SAT searches had unresolved runs and give no general certificate. The unrestricted integral and fractional questions remain open.
