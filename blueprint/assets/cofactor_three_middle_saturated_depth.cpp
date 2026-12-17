#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>

int choose2(int n) { return n * (n - 1) / 2; }

int ceil_log2(int n) {
    int exponent = 0;
    for (int power = 1; power < n; power *= 2) ++exponent;
    return exponent;
}

int saving4(int d, int s, int delta, int r) {
    const int z = std::max(0, d - s - delta);
    const int bound = 2 * delta <= d - s ? d + z : 2 * d - s;
    const int k = std::max(0, bound - s * r);
    return std::max(0, 4 * z * z - k * k);
}

int exact_x2(int d, int u, int t, int s) {
    if (t == 0) return 0;
    const int v = u - t;
    const int ell = s * u - choose2(d - s);
    const int core2 = u * u - v * v - 3 * t - 2 * v + 2;
    const int low = (t + s - 1) / s;
    const int kink = 1 + core2 / (2 * s * u);
    const std::array<int, 4> choices = {low, t, std::clamp(kink, low, t),
                                        std::clamp(kink + 1, low, t)};
    int best = -100000000;
    for (int b : choices) {
        best = std::max(best, s * std::min(core2, 2 * s * u * (b - 1)) + 2 * ell * b);
    }
    return best;
}

int metadata(int n, int d, int t, int v, int s, int delta, int r_min) {
    const int r_max = std::min(v, choose2(s));
    const int first_orders = std::min(d + delta - 1, delta * ceil_log2(d + delta));
    const int second_orders = std::min(v - 1, std::min(v - r_min, choose2(delta)) * ceil_log2(v));
    const int flag = std::min(r_max - 1, (s - 2) * ceil_log2(r_max));
    const int defining_pairs = r_max * ceil_log2(s - 1);
    const int deeper_layers = t == 0 ? 0 : 3 * t - 2 + t * ceil_log2(s * std::max(t, r_max));
    return first_orders + second_orders + flag + defining_pairs + deeper_layers +
           7 * ceil_log2(n + 1) + 4;
}

int binomial_cost(int n, int k) {
    k = std::min(k, n - k);
    if (k == 0) return 0;
    int exponent = 0;
    for (int scale = k; scale < 3 * n; scale *= 2) ++exponent;
    return std::min({n, k * ceil_log2(n + 1), k * exponent});
}

int depth_metadata(int n, int d, int t, int v, int s, int delta, int r) {
    const int first_orders = binomial_cost(d + delta - 1, delta);
    const int second_orders = binomial_cost(v - 1, v - r);
    const int flag = binomial_cost(r - 1, s - 2);
    int defining_pairs = (r - s + 1) * ceil_log2(s - 1);
    for (int i = 1; i < s; ++i) defining_pairs += ceil_log2(i);
    int deeper_layers = 0;
    if (t != 0) {
        const bool elementary = delta == 0 || v == r;
        deeper_layers = t + (elementary ? t - 1 : (8 * (t - 1) + 4) / 5);
    }
    return first_orders + second_orders + flag + defining_pairs + deeper_layers +
           7 * ceil_log2(n + 1) + 4;
}

int selected_pairs(int s, int r) {
    const int slack = choose2(s) - r;
    int count = s * r;
    for (int k = 1; k <= s; ++k) {
        count -= std::max({0, k - 2, choose2(k - 1) - slack});
    }
    return count;
}

int power_and_linear(int x, int low, int coefficient) {
    const int vertex = (coefficient + x + 1) / 2;
    int best = 0;
    for (int r : {std::clamp(vertex, low, x), std::clamp(vertex + 1, low, x)}) {
        best = std::max(best, coefficient * r + (r - 1) * (x - r));
    }
    return best;
}

struct DepthCounter {
    int s, c, stride, order_exponent;
    const int missing = -100000000;
    std::vector<int> values;

    DepthCounter(int n, int d, int s, int order_exponent)
        : s(s), c(choose2(d - s)), stride(n + 1), order_exponent(order_exponent),
          values(stride * stride, missing) {}

    int lower_rank(int x) const { return (x + order_exponent - 1) / order_exponent; }

    int pair_cost(int candidates, int y) const {
        int k = order_exponent == 1 ? y : std::min(y, candidates / 2);
        return binomial_cost(candidates, k);
    }

    int tail(int x, int remaining) {
        if (remaining == 0) return power_and_linear(x, lower_rank(x), 0);
        int& best = values[x * stride + remaining];
        if (best != missing) return best;
        for (int y = 1; y <= std::min(remaining, s * x); ++y) {
            const int rest = tail(y, remaining - y) + pair_cost(s * x, y)
                           - lower_rank(y) * (remaining + 1);
            for (int b = (y + s - 1) / s; b <= std::min(x, y); ++b) {
                const int coefficient = remaining + s * (remaining - y + b);
                const int cost = power_and_linear(x, lower_rank(x), coefficient)
                               + b * (s * (y - b + 1) - c);
                best = std::max(best, cost + rest);
            }
        }
        return best;
    }

    int first(int v, int t, int r) {
        if (t == 0) return 0;
        int best = missing;
        const int selected = selected_pairs(s, r);
        for (int y = 1; y <= std::min({t, s * v, order_exponent * selected}); ++y) {
            const int rest = selected * (t - y) + tail(y, t - y) + pair_cost(selected, y)
                           - lower_rank(y) * (t + 1);
            const int linear = s * (r + y + 1) - c;
            const int low = (y + s - 1) / s;
            const int high = std::min(v, y);
            const int vertex = linear / (2 * s);
            for (int b : {std::clamp(vertex, low, high), std::clamp(vertex + 1, low, high)}) {
                best = std::max(best, rest + b * (linear - s * b));
            }
        }
        return best;
    }
};

bool check(int n) {
    const auto class_two_normal = 4 * (2LL*n*n*n - 12LL*n*n) + 108LL*(11*n+1);
    const auto normal_target = 4 * (2LL*n*n*n - 45LL*n - 74);
    const auto class_two_neither = 8LL*n*n*n + 108LL*(2*n+1+4*ceil_log2(n+1));
    const auto neither_target = 4 * (2LL*n*n*n + 6LL*n*n - 39LL*n - 90);
    const bool split_class_two = class_two_normal + 216 <= normal_target &&
                                 class_two_neither + 216 <= neither_target;
    if (!split_class_two) {
        std::cerr << "The central elementary bound fails at " << n << ".\n";
        return false;
    }
    int failures = 0;
    int depth_checks = 0;
    std::tuple<long long, int, int, int, int, int> worst{};
    for (int d = (5 * n + 7) / 8; 3 * d < 2 * n + 5; ++d) {
        const auto normal = 4 * (2LL*n*n*n - 45LL*n - 74) - 108LL*(n+1);
        const auto neither = 4 * (2LL*n*n*n + 6LL*n*n - 39LL*n - 90) - 27LL*(2*d*d + 4*d*(n-d) + 52);
        const auto target108 = std::min(normal, neither) - 216;
        if (54LL * n * d * (n - d) + 108 * ceil_log2(n+1) <= target108) continue;
        for (int u = 1; d + u <= n; ++u) {
            const int delta = n - d - u;
            const int base2 = d * d * u + d * u + 2 * (d - 1) * delta;
            for (int s = 2; s <= d && choose2(s - 1) <= u; ++s) {
                const int r_min = std::max(s - 1, choose2(s - 1));
                if (r_min > u) continue;
                const int t_max = u - r_min;
                const int t_min = std::max(0, u - choose2(s) - choose2(delta));
                const int ell = s * u - choose2(d - s);
                const int c2 = u * u - r_min * r_min;
                int upper_x2 = s * c2 + 2 * std::max(0, ell) * t_max;
                if (ell <= 0) {
                    const auto product = std::int64_t(std::min(c2, 2 * u * t_max)) *
                                         std::max(0, s * s * u + ell);
                    const int correction = int((product + s * u - 1) / (s * u));
                    upper_x2 = std::max(0, 2 * ell + correction);
                }
                const int upper_e2 = base2 - 2 * r_min * r_min + t_max * (t_max - 1) + upper_x2;
                const int allowance4 = 4 * (metadata(n, d, t_max, u - t_min, s, delta, r_min) + 2);
                if (27LL * (2 * upper_e2 - saving4(d, s, delta, r_min) + allowance4) <=
                    target108) continue;

                for (int t = t_min; t <= t_max; ++t) {
                    if (t == 0 && delta == 0) continue;
                    const int v = u - t;
                    const int r = std::max(r_min, v - choose2(delta));
                    if (r > choose2(s)) continue;
                    const int e = v - r;
                    const int upper2 = base2 - 2 * r * r - 2 * e + t * (t - 1) + exact_x2(d, u, t, s);
                    const int fixed_allowance4 = 4 * (metadata(n, d, t, v, s, delta, r_min) + 2);
                    const auto lhs = 27LL * (2 * upper2 - saving4(d, s, delta, r) + fixed_allowance4);
                    if (lhs <= target108) continue;
                    for (int actual_r = r; actual_r <= std::min(v, choose2(s)); ++actual_r) {
                        ++depth_checks;
                        const int actual_e = v - actual_r;
                        DepthCounter depth(n, d, s, 1 + std::min(delta, actual_e));
                        const int exact2 = base2 - 2 * actual_r * actual_r - 2 * actual_e +
                                           2 * depth.first(v, t, actual_r);
                        const int exact_allowance4 = 4 * depth_metadata(n, d, t, v, s, delta, actual_r);
                        const auto exact_lhs = 27LL * (2 * exact2 - saving4(d, s, delta, actual_r) + exact_allowance4);
                        if (exact_lhs > target108) {
                            ++failures;
                            worst = std::max(worst, std::make_tuple(exact_lhs - target108, d, u, t, s, actual_r));
                        }
                    }
                }
            }
        }
    }
    if (failures) {
        const auto [gap, d, u, t, s, r] = worst;
        std::cout << n << ' ' << failures << ' ' << depth_checks << ' ' << gap;
        std::cout << ' ' << d << ' ' << u << ' ' << t << ' ' << s << ' ' << r << std::endl;
    }
    return failures == 0;
}

int main(int argc, char** argv) {
    const int lower = argc > 1 ? std::atoi(argv[1]) : 47;
    const int upper = argc > 2 ? std::atoi(argv[2]) : 264;
    if (lower < 47 || lower > upper || upper > 264) {
        std::cerr << "Expected 47 <= lower <= upper <= 264.\n";
        return 1;
    }
    int start = lower;
    for (int n = lower; n <= upper; ++n) {
        if (!check(n)) start = n + 1;
    }
    std::cout << "Checked the consecutive range " << start << " through " << upper << ".\n";
    return start == lower ? 0 : 1;
}
