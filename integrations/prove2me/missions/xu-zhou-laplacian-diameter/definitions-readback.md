**Adjacency matrix.** For every natural number n and every simple graph G on the labels V = {i ∈ ℕ ∣ i < n}, the matrix with rows and columns indexed by V has real entry 1 at (i,j) when i and j are adjacent and real entry 0 otherwise. The diagonal is zero, and at n = 0 the matrix is empty.

**Degree.** For every natural number n, every simple graph on V = {i ∈ ℕ ∣ i < n}, and every label i ∈ V, sum over all j ∈ V the real indicator that i and j are adjacent. This gives the number of neighbors of i as a real number and gives zero at an isolated vertex. At n = 0 there is no label i to evaluate.

**Laplacian.** For every natural number n and every simple graph G on V = {i ∈ ℕ ∣ i < n}, its real Laplacian is the diagonal matrix of neighbor counts minus the matrix of adjacency indicators, with rows and columns indexed by V. Its diagonal entries are degrees, and an off-diagonal entry is −1 at an adjacent pair and 0 at a nonadjacent pair. At n = 0 the matrix is empty.

**Hermitian property.** For every natural number n and every simple graph on V = {i ∈ ℕ ∣ i < n}, the real matrix with each degree on the diagonal and with off-diagonal entries −1 for adjacent vertices and 0 otherwise equals its conjugate transpose. In the real case this is symmetry. At n = 0 it holds for the empty matrix.

**Spectral count.** For every natural number n, every simple graph G on V = {i ∈ ℕ ∣ i < n}, and any real numbers a and b, form the real symmetric matrix with degrees on the diagonal, off-diagonal entries −1 for adjacent pairs, and off-diagonal entries 0 otherwise. Count the positions in its real eigenvalue list, with multiplicity, whose values lie in the closed interval [a,b]. The count is a natural number, and it is zero if n = 0 or a > b.
