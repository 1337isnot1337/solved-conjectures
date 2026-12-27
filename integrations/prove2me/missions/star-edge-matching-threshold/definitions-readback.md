# Colored edge tables

For nonnegative integers n and t, an edge table has n rows and n columns representing separate vertex sets. Each cell is empty or holds one of t colors. Empty cells represent missing edges.

NoAlternation forbids the following pattern for any two distinct colors a and b. Starting in any row, move through a column to a second row, then through another column to a final row. The four successive cells may not have colors a, b, a, b. There are no explicit distinctness conditions on the indices. The final row may equal the starting row, so alternating four-cycles are forbidden too.

An A coloring uses each color at most once in each row and at most once in each column. It satisfies NoAlternation both as given and after transposition. A square consists of two distinct rows and two distinct columns with all four corners occupied. Its colors are read down the first column and back up the second. A C coloring is an A coloring in which every square has four distinct colors. A square-free star coloring is an A coloring with no square.

For any table property and fixed t, the attainable fractions are all rational numbers r/n for positive integers r and n such that some table with that property uses each of the t colors in exactly r cells. For t equal to zero the count condition is vacuous. A rational value belongs to the unbounded fractions if for every nonnegative integer k there is a t greater than k for which that value is attainable. The witnesses may vary with k.

Let s be the integer quotient of t by three. If the remainder is two, the defined optimum is 3(s + 1)(2s + 1) divided by the square of (3s + 2). For either other remainder it is (2s + 1) divided by (3s + 1). This gives one at t equal to zero.
