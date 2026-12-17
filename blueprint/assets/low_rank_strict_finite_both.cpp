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

struct DepthCounter {
    integer s, c, stride;
    const integer missing = -1'000'000'000;
    std::vector<integer> values;

    DepthCounter(integer n, integer d, integer h)
        : s(h+1), c(choose_two(d-s)), stride(n+1), values(stride*stride, missing) {}

    integer tail(integer x, integer remaining) {
        if (remaining == 0) return 0;
        integer& best = values[x * stride + remaining];
        if (best != missing) return best;
        for (integer y = 1; y <= std::min(remaining, s * x); ++y) {
            integer low = (y + s - 1) / s;
            integer high = std::min(x, y);
            integer linear = s * (x + y + 1) - c;
            integer vertex = linear / (2 * s);
            for (integer b : {std::clamp(vertex, low, high), std::clamp(vertex + 1, low, high)}) {
                integer cost = (s * x) * (remaining - y) + b * (linear - s * b);
                best = std::max(best, cost + tail(y, remaining - y));
            }
        }
        return best;
    }

    std::pair<integer, integer> first(integer v, integer t, integer m, integer map_delta) {
        if (t == 0) return {0, std::min(0LL, map_delta)};
        integer raw = missing;
        integer map = missing;
        integer selected = s * m - flag_total(s, m);
        for (integer y = 1; y <= std::min(t, s * v); ++y) {
            integer rest = selected * (t - y) + tail(y, t - y);
            integer linear = s * (m + y + 1) - c;
            for (integer b = (y + s - 1) / s; b <= std::min(v, y); ++b) {
                integer cost = rest + b * (linear - s * b);
                raw = std::max(raw, cost);
                map = std::max(map, cost + std::min(0LL, map_delta + c * b));
            }
        }
        return {raw, map};
    }
};

integer binomial_cost(integer n, integer k) {
    return std::min(n, std::min(k, n-k) * ceil_log(n + 1));
}

integer profile_data_cost(integer n, integer d, integer h, integer m, integer delta, integer e, integer t) {
    integer result = binomial_cost(d+delta-1, delta) + binomial_cost(m+e-1, e);
    result += binomial_cost(m-1, h-1) + (m-h)*ceil_log(h);
    for (integer k = 1; k <= h; ++k) result += ceil_log(k);
    if (t != 0) result += 3*t-2 + t*ceil_log((h+1)*std::max(m, t));
    return result + 5*ceil_log(n+1);
}

std::tuple<integer, integer, integer> breadth_profile(
    integer n, integer d, integer h, integer m, integer allowance, integer data
) {
    integer s = h + 1;
    integer result = -1'000'000'000;
    integer worst_delta = -1;
    integer worst_e = -1;
    integer multiplicity_cost = 5 + 2 * ceil_log(n + 1);
    integer map_delta = map_cost(d, h, m) - m * (choose_two(d) - m);
    std::vector<DepthCounter> exact;
    for (integer delta = 0; delta <= n - d - m; ++delta) {
        integer u = n - d - delta;
        for (integer e = 0; e <= std::min(choose_two(delta), u - m); ++e) {
            integer t = u - m - e;
            integer total = (d * d + d) * u - 2 * m * m - 2 * e + 2 * choose_two(t);
            total += 2 * (d - 1) * delta;
            integer z = std::max(0LL, d - s - delta);
            integer linear = std::max(0LL, 2 * d - s - s * m);
            if (2 * delta <= d - s) linear = std::max(0LL, d + z - s * m);
            integer twice_saving = 2 * z * z - (linear * linear + 1) / 2;
            integer adjustment = std::max(0LL, twice_saving - 2 * multiplicity_cost);
            integer estimate = total + twice_breadth(d, u, t, s) - adjustment;
            if (27 * estimate >= allowance) {
                if (exact.empty()) exact.emplace_back(n, d, h);
                auto [raw, map] = exact[0].first(m + e, t, m, map_delta);
                estimate = std::min(estimate, total + std::min(2 * raw - adjustment, 2 * map));
            }
            if (27 * estimate >= allowance) {
                integer local_data = profile_data_cost(n, d, h, m, delta, e, t);
                estimate += 2 * std::min(0LL, local_data - data);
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
    integer lower = argc > 1 ? std::atoll(argv[1]) : 95;
    integer upper = argc > 2 ? std::atoll(argv[2]) : 264;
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
            normal += 12 * (n + 2) - 108 - 54 * n - 54 * (n + 1);
            integer kernel_target = std::min(target - 27 * twice_weight, normal);
            integer rank_count = ceil_log(n);
            if (27 * (n * d * (n - d) + 2 * rank_count + 2) < kernel_target) continue;
            for (integer h = 4; h < d && h <= n - d; ++h) {
                for (integer m = h; m <= std::min(n - d, choose_two(h) - 1); ++m) {
                    integer allowance = kernel_target - 27 * (2 * data + 4);
                    integer map = twice_map_and_lifts(n, d, h, m);
                    if (27 * map < allowance) continue;
                    ++breadth_checks;
                    auto [breadth, delta, e] = breadth_profile(n, d, h, m, allowance, data);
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
