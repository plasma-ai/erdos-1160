"""Check the full cumulative group-count inequality at m=18."""

from order_comparison_262144 import upper_bounds
from order_196608 import kernel_rank_bounds
from cumulative_131072 import earlier_nonpowers, upper_half_131072, verify
from order_comparison_65536 import main_order_bound
from upper_half_65536 import new_order_bound, order_57344_bound


def main():
    earlier = earlier_nonpowers(15)
    dedicated_16 = {49152: main_order_bound(), 57344: order_57344_bound()}
    through_65535 = earlier + sum(
        new_order_bound(order, dedicated_16) for order in range(32769, 65536)
    )
    upper_half_18, _ = upper_bounds()
    nonpowers = through_65535 + upper_half_131072() + sum(upper_half_18.values())
    older_power = sum(kernel_rank_bounds().values())
    verify(18, 11, 7, nonpowers, older_power)


if __name__ == '__main__':
    main()
