"""Upper bounds at Frattini rank nine and ten in order 8192."""

from elementary_central_burnside import gaussian, orbit_count


def elementary_action_subgroup_bound(log_order):
    return sum(gaussian(log_order, rank, 2) for rank in range(log_order + 1))


def upper_rank_nine():
    action_bound = elementary_action_subgroup_bound(6)
    elementary_central = orbit_count(9, 4)
    elementary_noncentral = action_bound * 2**126
    three_generator_abelian = 2 * 2**135 + action_bound * 2**126
    lower_rank_abelian = 3 * action_bound * 2**126
    nonabelian = 9 * action_bound * 2**90
    return (
        elementary_central + elementary_noncentral + three_generator_abelian
        + lower_rank_abelian + nonabelian
    )


def upper_rank_ten():
    action_bound = elementary_action_subgroup_bound(3)
    elementary_central = orbit_count(10, 3)
    elementary_noncentral = action_bound * 2**100
    non_elementary_abelian = 2 * action_bound * 2**110
    nonabelian = 2 * action_bound * 2**55
    return elementary_central + elementary_noncentral + non_elementary_abelian + nonabelian


if __name__ == "__main__":
    nine, ten = upper_rank_nine(), upper_rank_ten()
    assert nine < 2**143
    assert ten < 2**131
    print(9, nine)
    print(10, ten)
