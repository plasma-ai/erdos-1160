"""Print the supplementary fixed-rank bounds for ranks 4 through 14 and orders 2^25 through 2^41.

Each row n d U bounds the number of groups of order 2^n and Frattini rank d by 2^U.
"""

from layer_count import layer_bound

# The bound at each rank does not depend on the other ranks.
rank_range = range(4, 15)
for n in range(25, 42):
    m = n + 3
    comparison = 4 * (4 * m**3 - 24 * m * m - 27 * n * n - 5400) // 54
    _, ranks = layer_bound(n, comparison, rank_range=rank_range)
    for d in rank_range:
        print(n, d, (ranks[d] - 1).bit_length())
