#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <string>
#include <vector>

int choose2(int n) { return n * (n - 1) / 2; }

int ceil_log2(int n) {
    int result = 0;
    for (int power = 1; power < n; power *= 2) ++result;
    return result;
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
    int best = std::numeric_limits<int>::min();
    for (int b : choices) {
        best = std::max(best, s * std::min(core2, 2 * s * u * (b - 1)) + 2 * ell * b);
    }
    return best;
}

int binomial_bits(int n, int k) {
    assert(0 <= k && k <= n);
    __uint128_t value = 1;
    int shift = 0;
    const __uint128_t limit = __uint128_t(1) << 112;
    for (int i = 1; i <= std::min(k,n-k); ++i) {
        value = (value * (n-i+1) + i-1) / i;
        while (value > limit) {
            value = (value+1)/2;
            ++shift;
        }
    }
    for (--value; value != 0; value >>= 1) ++shift;
    return shift;
}

int canonical_flag_bits(int h, int r) {
    assert(h<=11);
    std::vector<std::uint64_t> counts(r+1);
    counts[0] = 1;
    for (int k = 1; k <= h; ++k) {
        std::vector<std::uint64_t> next(r+1);
        std::uint64_t choices = 1;
        for (int i = 1; i <= std::min(k,r); ++i) {
            choices = choices*(k-i+1)/i;
            for (int used = 0; used <= r-i; ++used) next[used+i] += counts[used]*choices;
        }
        counts = std::move(next);
    }
    if (counts[r] == 0) return 0;
    int exponent = 0;
    for (auto value = counts[r]-1; value != 0; value >>= 1) ++exponent;
    return exponent;
}

int ceil_power_sum(std::map<int,unsigned> summands) {
    int highest = std::numeric_limits<int>::min();
    int nonzero = 0;
    for (auto entry = summands.begin(); entry != summands.end(); ++entry) {
        const auto [exponent, count] = *entry;
        if (count>1) summands[exponent+1] += count/2;
        if (count%2) {
            highest = exponent;
            ++nonzero;
        }
    }
    return highest+(nonzero>1);
}

int saving4(int d, int s, int delta, int r) {
    const int z = std::max(0,d-s-delta);
    std::map<int,unsigned> choices;
    for (int q = 0; q <= z; ++q) {
        ++choices[-(z-q)*(z-q)-s*r*q];
    }
    return -4*ceil_power_sum(std::move(choices));
}

struct DepthCounter {
    int s, outside, stride;
    bool elementary;
    static constexpr int missing = std::numeric_limits<int>::min();
    std::vector<int> values, weighted;

    DepthCounter(int n, int d, int rank, bool elementary_layers)
        : s(rank), outside(choose2(d-rank)), stride(n+1),
          elementary(elementary_layers), values(stride*stride,missing), weighted(stride*stride,missing) {}

    int tail(int x, int remaining) {
        const int power_saving = choose2(x) - (elementary ? 0 : (x-1)*(x-1)/4);
        if (remaining == 0) return -power_saving;
        int& best = values[x*stride+remaining];
        if (best != missing) return best;
        for (int y = 1; y <= std::min(remaining,s*x); ++y) {
            const int defining = elementary ? y : 1;
            const int available = s*x-defining;
            const int base = available*(remaining-y)+tail(y,remaining-y)-power_saving;
            for (int b = (y+s-1)/s; b <= std::min(x,y); ++b) {
                const int lead = std::min(s*b*(x+y-b+1)-defining*(y+1),available*y);
                best = std::max(best,base+lead-outside*b);
            }
        }
        return best;
    }

    int weighted_tail(int x, int remaining) {
        const int power_saving = choose2(x);
        if (remaining == 0) return -power_saving;
        int& stored = weighted[x*stride+remaining];
        if (stored != missing) return stored;
        std::map<int,unsigned> counts;
        for (int y = 1; y <= std::min(remaining,s*x); ++y) {
            const int pairs = s*x;
            const int available = pairs-y;
            const int base = available*(remaining-y)+weighted_tail(y,remaining-y)
                           -power_saving+binomial_bits(pairs,y);
            for (int b = (y+s-1)/s; b <= std::min(x,y); ++b) {
                const int lead = std::min(s*b*(x+y-b+1)-y*(y+1),available*y);
                ++counts[base+lead-outside*b];
            }
        }
        return stored = ceil_power_sum(std::move(counts));
    }

    int weighted_first(int v, int t, int r, int map_change = 0, int constraint = 0) {
        if (t == 0) return std::min(constraint,map_change);
        int selected = 0;
        for (int k = 1; k <= s; ++k) {
            selected += r-std::max({0,k-2,choose2(k-1)-choose2(s)+r});
        }
        std::map<int,unsigned> counts;
        for (int y = 1; y <= std::min(t,s*v); ++y) {
            if (y>selected) continue;
            const int base = (selected-y)*(t-y)+weighted_tail(y,t-y)+binomial_bits(selected,y);
            for (int b = (y+s-1)/s; b <= std::min(v,y); ++b) {
                if (b==1 && y>2) continue;
                const int lead = std::min(s*b*(r+y-b+1)-y*(y+1),(s*r-y)*y);
                ++counts[base+lead-outside*b+std::min(constraint,map_change+outside*b)];
            }
        }
        return ceil_power_sum(std::move(counts));
    }

    int first(int v, int t, int r, int map_change = 0, int constraint = 0) {
        if (t == 0) return std::min(constraint,map_change);
        int selected = 0;
        for (int k = 1; k <= s; ++k) {
            selected += r-std::max({0,k-2,choose2(k-1)-choose2(s)+r});
        }
        int best = missing;
        for (int y = 1; y <= std::min(t,s*v); ++y) {
            const int defining = elementary ? y : 1;
            if (defining > selected) continue;
            const int base = (selected-defining)*(t-y)+tail(y,t-y);
            for (int b = (y+s-1)/s; b <= std::min(v,y); ++b) {
                if (elementary && b == 1 && y > 2) continue;
                const int lead = std::min(s*b*(r+y-b+1)-defining*(y+1),(s*r-defining)*y);
                const int change = std::min(constraint,map_change+outside*b);
                best = std::max(best,base+lead-outside*b+change);
            }
        }
        return best;
    }
};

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
    if (2*h-m>=10 || (d<=h+3 && 2*h-m>=9)) {
        integer first = (d == h + 1) ? 0 : h * (d - 1 - h) + 2;
        integer remaining = (m == h) ? 0 : (m - h) * (c - m) + 2;
        raw = std::min(raw, d + first + remaining);
    }
    if (d<=h+2 && 2*h-m>=8) {
        const integer common_factor = d+h*(d-1-h)+(m-h)*(c-m)+4;
        const integer full_wedge = 4*(d-4)+(m-6)*(c-m)+4;
        raw = std::min(raw,std::max(common_factor,full_wedge)+1);
    }
    if (2 * a > d) return raw;
    integer low = a == 1 ? 2*d-2 : a*(2*d-2*a-1)+2;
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
            integer exponent = rank_two * (2*d-2) + (dimension - rank_two) * low;
            exponent += (m - dimension) * (c - m) + 2;
            bound = std::max(bound, exponent);
            break;
        }
    }
    integer union_cost = ceil_log(stop - q + 1);
    return std::min(raw, bound + union_cost);
}


int deeper_metadata(int t, int s, int r) {
    return t == 0 ? 0 : 3*t-2+t*ceil_log2(s*std::max(t,r));
}

int metadata(int n, int d, int t, int v, int s, int delta, int r) {
    const int first_orders = binomial_bits(d+delta-1,delta);
    const int second_orders = binomial_bits(v-1,v-r);
    const int separate_flag = binomial_bits(r-1,s-2)+r*ceil_log2(s-1);
    const int flag = delta<=1 && s<=12 ? canonical_flag_bits(s-1,r) : separate_flag;
    return first_orders+second_orders+flag+deeper_metadata(t,s,r)+5*ceil_log2(n+1)+4;
}

int map_bound4(int n, int d, int s, int r) {
    const int h = s - 1;
    const int gap = choose2(h) - r;
    if (gap <= 0) return std::numeric_limits<int>::max() / 2;
    int a = h - 2;
    int q = h - 1;
    if (gap <= 3) {
        const std::array<int, 3> losses = {4, 2, 1};
        q = h - losses[gap-1];
    } else {
        for (a = 1; (a+1)*(2*h-a-2)/2 < r + 4; ++a) {}
    }
    assert(0 <= a && a <= h-2 && 0 <= q && q <= r);
    const int alternatings = a <= d/2 ? std::min(choose2(d), a*(2*d-2*a-1)+5) : choose2(d);
    const int w = n - d - r;
    int selection = 0;
    for (int k = 1; k <= s; ++k) {
        selection += r - std::max({0, k-2, choose2(k-1)-choose2(s)+r});
    }
    int maps = (r-q) * (choose2(d)-r) + q * alternatings;
    if (n <= 140) maps = std::min(maps, r * (choose2(d)-r));
    maps += 2;
    return 4*(maps+choose2(d)*w+selection*w)
           +2*s*w*w+2*(n*n-d*d);
}

std::pair<int, std::array<int, 5>> upper4(int n, int d, int depth_cap) {
    if (d == 1 || d == n) return {0, {}};
    int best = 4 * n;
    std::map<int,unsigned> summands{{n,1}};
    const int profile_tax = 20*ceil_log2(n+1);
    std::array<int, 5> witness{};
    {
        std::map<std::pair<int,bool>, DepthCounter> depths;
        std::vector<std::vector<int>> map(d+1, std::vector<int>(n-d+1,
                                                std::numeric_limits<int>::max()/2));
        for (int s = 2; s <= d && s-1 <= n-d; ++s) {
            for (int r = s-1; r <= n-d && r < choose2(s-1); ++r)
                map[s][r] = map_bound4(n, d, s, r);
        }
        for (int u = n-d; u >= 1; --u) {
            const int delta = n - d - u;
            const int base2 = d * d * u + d * u + 2 * (d - 1) * delta;
            for (int s = 2; s <= d && s - 1 <= u; ++s) {
                const int r_min = s - 1;
                const int t_max = u - r_min;
                const int t_min = std::max(0, u - choose2(s) - choose2(delta));
                for (int t = t_min; t <= std::min(t_max,depth_cap); ++t) {
                    const int v = u - t;
                    const int fixed_r_min = std::max(r_min, v - choose2(delta));
                    const int fixed_r_max = std::min(choose2(s), v);
                    if (fixed_r_min > fixed_r_max) continue;
                    const auto e2 = base2 + t * (t - 1) + exact_x2(d, u, t, s);
                    for (int r = fixed_r_min; r <= fixed_r_max; ++r) {
                        const auto raw_allowance4 = 4*metadata(n,d,t,v,s,delta,r)-profile_tax;
                        const int raw = 2*(e2-2*r*r-2*(v-r))-saving4(d,s,delta,r)+raw_allowance4;
                        int upper = std::min(raw,map[s][r]+raw_allowance4);
                        if (n <= 140 && upper > best-160) {
                            const bool elementary = delta<=1 || v==r;
                            auto& depth = depths.try_emplace(std::pair{s, elementary}, n, d, s, elementary).first->second;
                            const int base4 = raw - 2 * exact_x2(d,u,t,s);
                            const int first = depth.first(v,t,r);
                            if (first == DepthCounter::missing) continue;
                            const int improved = base4+4*first;
                            upper = std::min(upper,improved);
                            const int deeper_record = deeper_metadata(t,s,r);
                            if (elementary && t>0) {
                                const int joint = depth.weighted_first(v,t,r);
                                upper = std::min(upper,base4+4*(joint-deeper_record));
                            }
                            if (upper > best-160 && r < choose2(s-1)) {
                                const int map_change = static_cast<int>(map_cost(d,s-1,r)) - r*(choose2(d)-r);
                                const int with_map = depth.first(v,t,r,map_change);
                                const int restored = base4+saving4(d,s,delta,r);
                                upper = std::min(upper,restored+4*with_map);
                                if (elementary && t>0) {
                                    const int joint = depth.weighted_first(v,t,r,map_change);
                                    upper = std::min(upper,restored+4*(joint-deeper_record));
                                }
                                if (n<=40) {
                                    const int z = std::max(0,d-s-delta);
                                    std::map<int,unsigned> normalized;
                                    for (int q = 0; q <= z; ++q) {
                                        const int rank_adjust = -(z-q)*(z-q);
                                        const int leading_constraint = -s*r*q;
                                        int exponent = depth.first(v,t,r,map_change,leading_constraint);
                                        if (elementary && t>0) {
                                            exponent = std::min(exponent,depth.weighted_first(v,t,r,
                                                map_change,leading_constraint)-deeper_record);
                                        }
                                        ++normalized[exponent+rank_adjust];
                                    }
                                    upper = std::min(upper,restored+4*ceil_power_sum(std::move(normalized)));
                                }
                            }
                        }
                        ++summands[std::max(0,(upper+3)/4)];
                        if (upper > best) {
                            best = upper;
                            witness = {d, u, t, s, r};
                        }
                    }
                }
            }
        }
    }
    return {std::min(4*ceil_power_sum(std::move(summands)),2*n*d*(n-d)),witness};
}

int main(int argc, char **argv) {
    if (argc > 1 && std::string(argv[1]) == "--depth-caps") {
        int n,d,cap;
        while (std::cin >> n >> d >> cap) {
            const auto [value, profile] = upper4(n,d,cap);
            std::cout << n << " " << d << " " << cap << " " << value;
            for (int coordinate : profile) std::cout << " " << coordinate;
            std::cout << '\n';
        }
        return 0;
    }
    const int lower = argc > 1 ? std::stoi(argv[1]) : 19;
    const int upper = argc > 2 ? std::stoi(argv[2]) : 59;
    for (int n = lower; n <= upper; ++n) {
        for (int d = 1; d <= n; ++d) {
            const auto [value, profile] = upper4(n,d,n);
            std::cout << n << " " << d << " " << value;
            for (int coordinate : profile) std::cout << " " << coordinate;
            std::cout << '\n';
        }
    }
    return 0;
}
