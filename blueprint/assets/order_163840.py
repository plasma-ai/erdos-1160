"""Bound groups of order 163840 via the action on five Sylow cosets."""

from screen_262144 import kernels

from cohomology_12288 import gaussian, gl, prime_part


def bound():
    sylow_exponent = 15
    normal_sylow = sum(
        kernels(sylow_exponent, rank) * (4**rank + prime_part(gl(rank), 5))
        for rank in range(1, sylow_exponent + 1)
    )
    neither_normal = 0
    for complement_exponent in (1, 2):
        kernel_exponent = sylow_exponent - complement_exponent
        for rank in range(4, kernel_exponent + 1):
            odd_actions = prime_part(gl(rank), 5)
            for moving_rank in range(1, rank // 4 + 1):
                fixed_rank = rank - 4 * moving_rank
                if complement_exponent == 1:
                    fixed_actions = sum(
                        gaussian(fixed_rank, i) * gaussian(fixed_rank - i, i) * gl(i)
                        for i in range(fixed_rank // 2 + 1)
                    )
                else:
                    fixed_actions = gl(fixed_rank)
                moving_actions = gl(moving_rank, 16)
                lift_exponent = (
                    (fixed_rank + moving_rank + 1) * (kernel_exponent - rank)
                    + fixed_rank
                )
                neither_normal += (
                    2**(complement_exponent - 1)
                    * kernels(kernel_exponent, rank)
                    * odd_actions
                    * fixed_actions
                    * moving_actions
                    * 2**lift_exponent
                )
    return normal_sylow + neither_normal


if __name__ == '__main__':
    upper_bound = bound()
    assert upper_bound < 2**247
    print('Order 163840 upper bound', upper_bound)
