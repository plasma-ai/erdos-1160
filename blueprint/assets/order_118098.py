"""Upper bound on the number of groups of order 2 * 3**10."""

from cohomology_12288 import gl, prime_part


def bound():
    groups_at_order_three_to_nine = 5_937_876_645
    central_extension_choices = 3**45
    action_choices = prime_part(gl(10, 3), 2)
    assert action_choices == 2**23
    return groups_at_order_three_to_nine * central_extension_choices * action_choices


if __name__ == '__main__':
    result = bound()
    assert result < 2**127
    print('Order 118098 upper bound', result)
