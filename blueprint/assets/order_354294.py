"""Bound groups of order 2 * 3**11 using two central extensions."""

from cohomology_12288 import gl, prime_part
from order_118098 import bound as earlier_bound


def bound():
    previous_action_choices = prime_part(gl(10, 3), 2)
    previous_kernel_bound, remainder = divmod(earlier_bound(), previous_action_choices)
    assert remainder == 0
    central_extension_choices = 3**55
    action_choices = prime_part(gl(11, 3), 2)
    assert action_choices == 2**24
    return previous_kernel_bound * central_extension_choices * action_choices


if __name__ == '__main__':
    upper_bound = bound()
    assert upper_bound < 2**215
    print('Order 354294 upper bound', upper_bound)
