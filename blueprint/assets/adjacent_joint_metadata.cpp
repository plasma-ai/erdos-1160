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

int saving4(int d, int s, int delta, int r) {
    const int z = std::max(0, d - s - delta);
    const int k = std::max(0, 2 * d - s - s * r);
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
    int best = std::numeric_limits<int>::min();
    for (int b : choices) {
        best = std::max(best, s * std::min(core2, 2 * s * u * (b - 1)) + 2 * ell * b);
    }
    return best;
}


int defining_pair_cost(int candidates, int y, bool elementary) {
    const int k = elementary ? std::min(y, candidates-y) : std::min(y, candidates/2);
    static std::map<std::pair<int,int>, int> costs;
    const auto key = std::pair{candidates,k};
    if (const auto found = costs.find(key); found != costs.end()) return found->second;

    std::vector<std::uint64_t> binomial{1};
    for (int i = 1; i <= k; ++i) {
        __uint128_t carry = 0;
        for (auto& word : binomial) {
            carry += __uint128_t(word) * (candidates-k+i);
            word = std::uint64_t(carry);
            carry >>= 64;
        }
        if (carry != 0) binomial.push_back(std::uint64_t(carry));
        carry = 0;
        for (auto word = binomial.rbegin(); word != binomial.rend(); ++word) {
            carry = (carry << 64) | *word;
            *word = std::uint64_t(carry / i);
            carry %= i;
        }
        if (carry != 0) std::abort();
        if (binomial.back() == 0) binomial.pop_back();
    }
    const int top = 64 - __builtin_clzll(binomial.back());
    const bool power_of_two = (binomial.back() & (binomial.back()-1)) == 0 &&
        std::all_of(binomial.begin(), binomial.end()-1, [](auto word) { return word == 0; });
    const int bits = 64 * (binomial.size()-1) + top - power_of_two;
    costs.emplace(key, bits);
    return bits;
}

int logarithm_of_sum(const std::vector<int>& terms) {
    const int largest = *std::max_element(terms.begin(),terms.end());
    constexpr int precision = 28;
    std::uint64_t scaled_sum = 0;
    for (const int term : terms) {
        const int shift = largest-term;
        scaled_sum += shift >= precision ? 1 : std::uint64_t(1) << (precision-shift);
    }
    const int bits = scaled_sum == 1 ? 0 : 64-__builtin_clzll(scaled_sum-1);
    return largest + bits - precision;
}

struct DepthCounter {
    int s, outside, stride;
    bool elementary, determined_squares;
    static constexpr int missing = std::numeric_limits<int>::min();
    std::vector<int> values;

    DepthCounter(int n, int d, int rank, bool elementary_layers, bool adjacent_squares = false)
        : s(rank), outside(choose2(d-rank)), stride(n+1),
          elementary(elementary_layers), determined_squares(adjacent_squares),
          values(stride*stride, missing) {}

    int tail(int x, int remaining) {
        const int power_saving = choose2(x) - (elementary ? 0 : (x-1)*(x-1)/4);
        if (remaining == 0) return -power_saving;
        int& best = values[x*stride+remaining];
        if (best != missing) return best;
        std::vector<int> terms;
        for (int y = 1; y <= std::min(remaining,s*x); ++y) {
            const int defining = elementary ? y : 1;
            const int available = s*x-defining;
            const int pair_cost = defining_pair_cost(s*x,y,elementary);
            const int base = available*(remaining-y)+tail(y,remaining-y)-power_saving
                             -(determined_squares ? x*y : 0);
            for (int b = (y+s-1)/s; b <= std::min(x,y); ++b) {
                int lead = std::min(s*b*(x+y-b+1),available*y) + pair_cost;
                if (determined_squares) lead = std::min(lead,available*y+2);
                const int term = base+lead-outside*b;
                if (elementary) terms.push_back(term);
                else best = std::max(best,term);
            }
        }
        if (!terms.empty()) best = logarithm_of_sum(terms);
        return best;
    }

    int first(int v, int t, int r, int map_change = 0, bool star_squares = false) {
        if (t == 0) return std::min(0,map_change);
        int selected = 0;
        for (int k = 1; k <= s; ++k) {
            selected += r-std::max({0,k-2,choose2(k-1)-choose2(s)+r});
        }
        int best = missing;
        std::vector<int> terms;
        for (int y = 1; y <= std::min(t,s*v); ++y) {
            const int defining = elementary ? y : 1;
            if (defining > selected) continue;
            const int pair_cost = defining_pair_cost(selected,y,elementary);
            int base = (selected-defining)*(t-y)+tail(y,t-y)
                       -(determined_squares ? r*y : 0);
            if (star_squares) {
                int saving = std::numeric_limits<int>::max();
                for (int k = 0; k <= r; ++k) {
                    const int rank = std::max(0,y-choose2(k+1));
                    if (rank <= r) saving = std::min(saving,rank+r*std::max(k,rank));
                }
                if (saving == std::numeric_limits<int>::max()) continue;
                base -= saving;
            }
            for (int b = (y+s-1)/s; b <= std::min(v,y); ++b) {
                if (elementary && b == 1 && y > 2) continue;
                int lead = std::min(s*b*(r+y-b+1),(selected-defining)*y)+pair_cost;
                if (determined_squares) lead = std::min(lead,(selected-defining)*y+2);
                const int change = std::min(0,map_change+outside*b);
                const int term = base+lead-outside*b+change;
                if (elementary) terms.push_back(term);
                else best = std::max(best,term);
            }
        }
        if (!terms.empty()) best = logarithm_of_sum(terms);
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
    if (2 * h - m >= 10) {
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


int profile_allowance(int n, int d) {
    std::uint64_t profiles = 0;
    for (int u = 1; u <= n-d; ++u) {
        const int delta = n-d-u;
        for (int s = 2; s <= d && s-1 <= u; ++s) {
            const int dimensions = (std::min(delta,d-s)+1)*(d-s+1);
            for (int t = std::max(0,u-choose2(s)-choose2(delta)); t <= u-s+1; ++t) {
                const int v = u-t;
                const int r_min = std::max(s-1,v-choose2(delta));
                const int r_max = std::min(choose2(s),v);
                profiles += dimensions * std::max(0,r_max-r_min+1);
            }
        }
    }
    int bits = 0;
    for (auto remaining = profiles == 0 ? 0 : profiles-1; remaining != 0; remaining >>= 1) ++bits;
    return bits;
}

int metadata(int d, int t, int v, int s, int delta, int r_min, int profile_bits) {
    const int r_max = std::min(v, choose2(s));
    const int first_orders = std::min(d + delta - 1, delta * ceil_log2(d + delta));
    const int second_orders = std::min(v - 1, std::min(v - r_min, choose2(delta)) * ceil_log2(v));
    const int flag = std::min(r_max - 1, (s - 2) * ceil_log2(r_max));
    const int defining_pairs = r_max * ceil_log2(s - 1);
    const int deeper_layers = t == 0 ? 0 : 3 * t - 2 + t * ceil_log2(s * std::max(t, r_max));
    return first_orders + second_orders + flag + defining_pairs + deeper_layers +
           profile_bits + 4;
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

std::pair<int, std::array<int, 5>> upper4(int n, int d) {
    if (d == 1 || d == n) return {0, {}};
    int best = 4 * n;
    std::array<int, 5> witness{};
    const int profile_bits = profile_allowance(n,d);
    {
        const int elementary4 = 2 * n * d * (n-d);
        std::map<std::pair<int,bool>, DepthCounter> depths;
        std::map<int, DepthCounter> square_depths;
        std::vector<std::vector<int>> map(d+1, std::vector<int>(n-d+1,
                                                std::numeric_limits<int>::max()/2));
        for (int s = 2; s <= d && s-1 <= n-d; ++s) {
            for (int r = s-1; r <= n-d && r < choose2(s-1); ++r)
                map[s][r] = map_bound4(n, d, s, r);
        }
        auto map_prefix = map;
        for (auto &row : map_prefix) {
            int running = 0;
            for (int r = 0; r < static_cast<int>(row.size()); ++r) {
                if (row[r] < std::numeric_limits<int>::max()/2) running = std::max(running,row[r]);
                row[r] = running;
            }
        }
        for (int u = n-d; u >= 1; --u) {
            const int delta = n - d - u;
            const int base2 = d * d * u + d * u + 2 * (d - 1) * delta;
            for (int s = 2; s <= d && s - 1 <= u; ++s) {
                const int r_min = s - 1;
                const int t_max = u - r_min;
                const int t_min = std::max(0, u - choose2(s) - choose2(delta));
                const int allowance4 = 4 * metadata(d, t_max, u - t_min, s, delta, r_min, profile_bits);
                if (u < choose2(s-1) && map_prefix[s][u] + allowance4 <= best) continue;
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
                if (2 * upper_e2 - saving4(d, s, delta, r_min) + allowance4 <= best) continue;
                for (int t = t_min; t <= t_max; ++t) {
                    const int v = u - t;
                    const int fixed_r_min = std::max(r_min, v - choose2(delta));
                    const int fixed_r_max = std::min(choose2(s), v);
                    if (fixed_r_min > fixed_r_max) continue;
                    const auto raw_allowance4 = 4 * metadata(d, t, v, s, delta, fixed_r_min, profile_bits);
                    const auto e2 = base2 + t * (t - 1) + exact_x2(d, u, t, s);
                    for (int r = fixed_r_min; r <= fixed_r_max; ++r) {
                        const int raw = 2*(e2-2*r*r-2*(v-r))-saving4(d,s,delta,r)+raw_allowance4;
                        if (raw <= best) break;
                        int upper = std::min({raw, elementary4, map[s][r] + raw_allowance4});
                        if (n <= 140 && upper > best) {
                            const bool elementary = delta <= 1;
                            auto& depth = depths.try_emplace(std::pair{s, elementary}, n, d, s, elementary).first->second;
                            const int pairs = t * ceil_log2(s * std::max({t,fixed_r_max,1}));
                            const int shapes = elementary && t > 0 ? 3*t - 2 : 0;
                            const int base4 = raw - 2 * exact_x2(d,u,t,s) - 4 * (pairs + shapes);
                            const int first = depth.first(v,t,r);
                            if (first == DepthCounter::missing) continue;
                            const int improved = base4 + 4 * first;
                            upper = std::min(upper,improved);
                            const int multiplicity = saving4(d,s,delta,r);
                            int map_change = 0;
                            if (upper > best && r < choose2(s-1)) {
                                map_change = static_cast<int>(map_cost(d,s-1,r)) - r*(choose2(d)-r);
                                const int with_map = depth.first(v,t,r,map_change);
                                upper = std::min(upper,base4+multiplicity+4*with_map);
                            }
                            if (upper > best && delta == 0) {
                                auto& squares = square_depths.try_emplace(s,n,d,s,true,true).first->second;
                                const int first_squares = squares.first(v,t,r,map_change);
                                upper = std::min(upper,base4+multiplicity+4*first_squares);
                                const int common_factor_gap = d == s ? 8 : d <= s+2 ? 9 : 10;
                                if (2*(s-1)-r >= common_factor_gap) {
                                    const int h = s-1;
                                    const int old_pairs = std::min(r-1,(s-2)*ceil_log2(r)) + r*ceil_log2(h);
                                    const int extra = r-h;
                                    const int new_pairs = defining_pair_cost(choose2(s)-h,extra,true);
                                    const int leading = extra == 0 ? 0 : extra*(choose2(d)-r)+2;
                                    const bool star_squares = extra == 0 && d == s;
                                    const int adapted_map = squares.first(v,t,r,leading-r*(choose2(d)-r),star_squares);
                                    const int adapted = base4+multiplicity+4*(adapted_map+new_pairs-old_pairs);
                                    upper = std::min(upper,adapted);
                                }
                            }
                        }
                        if (upper > best) {
                            best = upper;
                            witness = {d, u, t, s, r};
                        }
                    }
                }
            }
        }
    }
    return {std::min(best + 12, 2 * n * d * (n-d)), witness};
}

int main(int argc, char **argv) {
    const int lower = argc > 1 ? std::stoi(argv[1]) : 19;
    const int upper = argc > 2 ? std::stoi(argv[2]) : 59;
    for (int n = lower; n <= upper; ++n) {
        for (int d = 1; d <= n; ++d) {
            const auto [value, profile] = upper4(n,d);
            std::cout << n << " " << d << " " << value;
            for (int coordinate : profile) std::cout << " " << coordinate;
            std::cout << '\n';
        }
    }
    return 0;
}
