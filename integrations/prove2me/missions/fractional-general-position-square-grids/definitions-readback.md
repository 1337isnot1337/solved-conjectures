For each natural number $n$, a vertex is an ordered pair of integers from $0$ through $n-1$. There are no vertices when $n=0$.

For each natural number $n$ and each pair of vertices $x=(x_1,x_2)$ and $y=(y_1,y_2)$ with coordinates from $0$ through $n-1$, their taxicab distance is the natural number $|x_1-y_1|+|x_2-y_2|$.

For each natural number $n$, the grid is the undirected loopless graph on pairs of integers from $0$ through $n-1$ with two vertices adjacent exactly when the sum of their absolute coordinate differences is $1$. The graph at $n=0$ is empty.

For each natural number $n$, the fractional value is the real supremum of all real numbers $r$ for which there is a nonnegative real weight on each vertex of the square grid on coordinate pairs from $0$ through $n-1$, with total weight $r$. In this grid, two vertices are adjacent exactly when the sum of their absolute coordinate differences is $1$. For every ordered pair of vertices $u,v$ and every walk from $u$ to $v$ whose length equals the sum of the absolute coordinate differences of $u$ and $v$, the sum of weights along the walk's vertex list is at most $2$, counting the endpoints and each occurrence of each vertex. A zero-length walk uses its sole vertex once. At $n=0$ the sole feasible total is $0$.

For any natural numbers $n,s$, the checkerboard value is the real number $(n^2+1-2s^2)/(n-s)$, with $n,s$ interpreted as reals throughout the formula. This has value $0$ when $s=n$, by the total convention for real division by zero.
