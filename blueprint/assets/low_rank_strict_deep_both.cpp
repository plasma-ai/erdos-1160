#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>

using integer = long long;

integer choose_two(integer n) {
    return n * (n - 1) / 2;
}

integer ceil_log(integer n) {
    integer result = 0;
    for (--n; n != 0; n >>= 1) ++result;
    return result;
}

integer ceil_log_power_eight(integer n) {
    __uint128_t power = 1;
    for (int i = 0; i < 8; ++i) power *= n;
    integer result = 0;
    for (--power; power != 0; power >>= 1) ++result;
    return result;
}

std::pair<integer, integer> map_parameters(integer h, integer m) {
    integer gap = choose_two(h) - m;
    if (gap <= 3) {
        const std::array<integer, 3> loss{4, 2, 1};
        return {h - 2, h - loss[gap - 1]};
    }
    for (integer a = 1; a <= h - 2; ++a) {
        if ((a + 1) * (2 * h - a - 2) / 2 >= m + 4) return {a, h - 1};
    }
    std::abort();
}

integer map_cost(integer d, integer h, integer m) {
    integer c = choose_two(d);
    auto [a, q] = map_parameters(h, m);
    integer raw = m * (c - m) + 2;
    if (d == h + 1) {
        if (d >= 8 && m == h) return d;
        raw = std::min(raw, d * d + (m - h) * (c - m) + 2);
    }
    if (2 * h - m >= 13) {
        integer first = (d == h + 1) ? 0 : h * (d - 1 - h) + 2;
        integer remaining = (m == h) ? 0 : (m - h) * (c - m) + 2;
        raw = std::min(raw, d + first + remaining);
    }
    if (2 * a > d) return raw;
    integer low = a * (2 * d - 2 * a - 1) + 5;
    integer gap = choose_two(h) - m;
    if (gap > 3) return std::min(raw, q * low + (m - q) * (c - m) + 2);

    integer stop = std::min(h + 2, m);
    integer bound = stop * low + (m - stop) * (c - m) + 2;
    integer high_coverage = 430LL << (2 * h - 3 - gap);
    integer total_coverage = 250LL << (2 * h - 3);
    for (integer dimension = q; dimension < stop; ++dimension) {
        for (integer rank_two = 0; rank_two <= dimension; ++rank_two) {
            integer rank_two_coverage = 750 * ((1LL << rank_two) - 1) * (1LL << (h - 3));
            integer other_low_coverage = 750 * ((1LL << dimension) - (1LL << rank_two));
            if (rank_two_coverage + other_low_coverage + high_coverage < total_coverage) continue;
            integer exponent = rank_two * (2 * d + 2) + (dimension - rank_two) * low;
            exponent += (m - dimension) * (c - m) + 2;
            bound = std::max(bound, exponent);
            break;
        }
    }
    integer union_cost = ceil_log(stop - q + 1);
    return std::min(raw, bound + union_cost);
}

integer flag_total(integer s, integer m) {
    integer slack = choose_two(s) - m;
    integer flag = 0;
    for (integer k = 1; k <= s; ++k) {
        flag += std::max({0LL, k - 2, choose_two(k - 1) - slack});
    }
    return flag;
}

integer twice_map_and_lifts(integer n, integer d, integer h, integer m) {
    integer s = h + 1;
    integer c = choose_two(d);
    integer w = n - d - m;
    integer map = map_cost(d, h, m);
    integer flag = flag_total(s, m);
    integer lifts = 2 * (c + s * m - flag) * w + s * w * w;
    integer powers = 2 * d * (n - d) + (n - d) * (n - d);
    return 2 * map + lifts + powers;
}

integer twice_breadth(integer d, integer u, integer t, integer s) {
    if (t == 0) return 0;
    integer v = u - t;
    integer twice_core = u * u - v * v - 3 * t - 2 * v + 2;
    integer slope = s * u - choose_two(d - s);
    integer min_b = (t + s - 1) / s;
    integer cross = 1 + twice_core / (2 * s * u);
    integer result = -1'000'000'000;
    for (integer b : {min_b, t, std::clamp(cross, min_b, t), std::clamp(cross + 1, min_b, t)}) {
        integer twice_term = s * std::min(twice_core, 2 * s * u * (b - 1)) + 2 * slope * b;
        result = std::max(result, twice_term);
    }
    return result;
}

integer binomial_cost(integer n, integer k) {
    k = std::min(k, n-k);
    if (k == 0) return 0;
    integer exponent = 0;
    for (integer scale = k; scale < 3 * n; scale *= 2) ++exponent;
    return std::min({n, k * ceil_log(n + 1), k * exponent});
}

integer power_and_linear(integer x, integer low, integer coefficient) {
    integer vertex = (coefficient + x + 1) / 2;
    integer best = 0;
    for (integer r : {std::clamp(vertex, low, x), std::clamp(vertex + 1, low, x)}) {
        best = std::max(best, coefficient * r + (r - 1) * (x - r));
    }
    return best;
}

struct DepthCounter {
    integer s, c, stride, order_exponent;
    const integer missing = -1'000'000'000;
    std::vector<integer> values;

    DepthCounter(integer n, integer d, integer h, integer order_exponent)
        : s(h+1), c(choose_two(d-s)), stride(n+1), order_exponent(order_exponent),
          values(stride*stride, missing) {}

    integer lower_rank(integer x) const { return (x + order_exponent - 1) / order_exponent; }

    integer pair_cost(integer candidates, integer y) const {
        integer k = order_exponent == 1 ? y : std::min(y, candidates / 2);
        return binomial_cost(candidates, k);
    }

    integer tail(integer x, integer remaining) {
        if (remaining == 0) return power_and_linear(x, lower_rank(x), 0);
        integer& best = values[x * stride + remaining];
        if (best != missing) return best;
        for (integer y = 1; y <= std::min(remaining, s * x); ++y) {
            integer rest = tail(y, remaining-y) + pair_cost(s*x, y) - lower_rank(y)*(remaining+1);
            for (integer b = (y + s - 1) / s; b <= std::min(x, y); ++b) {
                integer coefficient = remaining + s * (remaining-y+b);
                integer cost = power_and_linear(x, lower_rank(x), coefficient)
                             + b * (s*(y-b+1)-c);
                best = std::max(best, cost + rest);
            }
        }
        return best;
    }

    integer first(integer v, integer t, integer m, integer map_delta, integer adjustment) {
        if (t == 0) return std::min(-adjustment, 2 * std::min(0LL, map_delta));
        integer result = missing;
        integer selected = s*m - flag_total(s, m);
        for (integer y = 1; y <= std::min({t, s*v, order_exponent*selected}); ++y) {
            integer rest = selected*(t-y) + tail(y, t-y) + pair_cost(selected, y) - lower_rank(y)*(t+1);
            integer linear = s*(m+y+1)-c;
            for (integer b = (y+s-1)/s; b <= std::min(v,y); ++b) {
                integer cost = rest + b*(linear-s*b);
                integer correction = std::min(-adjustment, 2 * std::min(0LL, map_delta+c*b));
                result = std::max(result, 2*cost + correction);
            }
        }
        return result;
    }
};

integer profile_data_cost(integer n, integer d, integer h, integer m, integer delta, integer e, integer t) {
    integer result = binomial_cost(d+delta-1, delta) + binomial_cost(m+e-1, e);
    integer flag_and_aux = binomial_cost(m-1, h-1) + (m-h)*ceil_log(h);
    for (integer k = 1; k <= h; ++k) flag_and_aux += ceil_log(k);
    result += std::min(flag_and_aux, binomial_cost(choose_two(h+1), m));
    if (t != 0) result += t + (e == 0 ? t-1 : (8*(t-1)+4)/5);
    return result + 5*ceil_log(n+1);
}

std::tuple<integer, integer, integer> breadth_profile(
    integer n, integer d, integer h, integer m, integer allowance, integer data,
    std::vector<DepthCounter>& depths
) {
    integer s = h + 1;
    integer result = -1'000'000'000;
    integer worst_delta = -1;
    integer worst_e = -1;
    integer multiplicity_cost = 5 + 2 * ceil_log(n + 1);
    integer map_delta = map_cost(d, h, m) - m * (choose_two(d) - m);
    for (integer delta = 0; delta <= n - d - m; ++delta) {
        integer u = n - d - delta;
        for (integer e = 0; e <= std::min(choose_two(delta), u - m); ++e) {
            integer t = u - m - e;
            integer total = (d * d + d) * u - 2 * m * m - 2 * e;
            total += 2 * (d - 1) * delta;
            integer z = std::max(0LL, d - s - delta);
            integer linear = std::max(0LL, 2 * d - s - s * m);
            if (2 * delta <= d - s) linear = std::max(0LL, d + z - s * m);
            integer twice_saving = 2 * z * z - (linear * linear + 1) / 2;
            integer adjustment = std::max(0LL, twice_saving - 2 * multiplicity_cost);
            integer estimate = total + 2*choose_two(t) + twice_breadth(d, u, t, s) - adjustment;
            if (27 * estimate >= allowance) {
                integer exponent = 1+std::min(delta,e);
                auto depth = std::find_if(depths.begin(), depths.end(), [exponent](const DepthCounter& candidate) {
                    return candidate.order_exponent == exponent;
                });
                if (depth == depths.end()) {
                    depths.emplace_back(n, d, h, exponent);
                    depth = depths.end()-1;
                }
                integer exact = total + depth->first(m+e, t, m, map_delta, adjustment);
                integer local_data = profile_data_cost(n, d, h, m, delta, e, t);
                estimate = std::min(estimate, exact+2*(local_data-data));
            }
            if (estimate > result) {
                result = estimate;
                worst_delta = delta;
                worst_e = e;
            }
        }
    }
    return {result, worst_delta, worst_e};
}

int main(int argc, char** argv) {
    integer lower = argc > 1 ? std::atoll(argv[1]) : 60;
    integer upper = argc > 2 ? std::atoll(argv[2]) : 94;
    assert(4 <= lower && lower <= upper && upper <= 264);
    integer total_failures = 0;
    for (integer n = lower; n <= upper; ++n) {
        integer logarithm = ceil_log_power_eight(n);
        integer data = ((2 * n + 2) * logarithm + 7) / 8 + 4 * n - 1;
        integer target_m = n + 3;
        integer target = 4 * target_m * target_m * target_m - 24 * target_m * target_m;
        target += 12 * target_m - 108 - 54 * n;
        integer failures = 0;
        integer breadth_checks = 0;
        std::tuple<integer, integer, integer, integer, integer, integer> worst{};
        for (integer d = 1; d <= 5 * n / 8; ++d) {
            integer twice_weight = d * d + 2 * d * (n - d) + 26;
            integer normal = 4 * (n + 2) * (n + 2) * (n + 2) - 24 * (n + 2) * (n + 2);
            normal += 12 * (n + 2) - 108 - 54 * n - 54 * (d + 1);
            integer kernel_target = std::min(target - 27 * twice_weight, normal);
            integer rank_count = ceil_log(n);
            if (27 * (n * d * (n - d) + 2 * rank_count + 2) < kernel_target) continue;
            for (integer h = 4; h < d && h <= n - d; ++h) {
                std::vector<DepthCounter> depths;
                for (integer m = h; m <= std::min(n - d, choose_two(h) - 1); ++m) {
                    integer allowance = kernel_target - 27 * (2 * data + 4);
                    integer map = twice_map_and_lifts(n, d, h, m);
                    if (27 * map < allowance) continue;
                    ++breadth_checks;
                    auto [breadth, delta, e] = breadth_profile(n, d, h, m, allowance, data, depths);
                    integer excess = 27 * std::min(breadth, map) - allowance;
                    if (excess >= 0) {
                        ++failures;
                        worst = std::max(worst, std::make_tuple(excess, d, h, m, delta, e));
                    }
                }
            }
        }
        if (failures || n == lower || n == upper || n % 10 == 0) {
            auto [excess, d, h, m, delta, e] = worst;
            std::cout << n << ' ' << failures << ' ' << breadth_checks;
            std::cout << ' ' << excess << ' ' << d << ' ' << h << ' ' << m << ' ' << delta << ' ' << e << std::endl;
        }
        total_failures += failures;
    }
    return total_failures == 0 ? 0 : 1;
}
