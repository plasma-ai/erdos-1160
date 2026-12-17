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

struct DepthCounter {
    int s, outside, stride;
    static constexpr int missing = std::numeric_limits<int>::min();
    std::vector<int> values;

    DepthCounter(int n, int d, int rank)
        : s(rank), outside(choose2(d-rank)), stride(n+1),
          values(stride*stride, missing) {}

    int max_breadth(int linear, int low, int high) const {
        const int vertex = linear / (2*s);
        const int a = std::clamp(vertex, low, high);
        const int b = std::clamp(vertex+1, low, high);
        return std::max(a*(linear-s*a), b*(linear-s*b));
    }

    int tail(int x, int remaining) {
        if (remaining == 0) return 0;
        int& best = values[x*stride+remaining];
        if (best != missing) return best;
        for (int y = 1; y <= std::min(remaining,s*x); ++y) {
            const int linear = s*(x+y+1)-outside;
            const int low = (y+s-1)/s;
            const int high = std::min(x,y);
            const int cost = s*x*(remaining-y) + max_breadth(linear,low,high);
            best = std::max(best,cost+tail(y,remaining-y));
        }
        return best;
    }

    int first_with_map(int v, int t, int r, int map_change) {
        if (t == 0) return std::min(0,map_change);
        int selected = 0;
        for (int k = 1; k <= s; ++k) {
            selected += r-std::max({0,k-2,choose2(k-1)-choose2(s)+r});
        }
        int best = missing;
        for (int y = 1; y <= std::min(t,s*v); ++y) {
            const int linear = s*(r+y+1)-outside;
            const int low = (y+s-1)/s;
            const int high = std::min(v,y);
            const int linear_cost = selected*(t-y)+tail(y,t-y);
            for (int b = low; b <= high; ++b) {
                const int improved = b*(linear-s*b)+std::min(0,map_change+outside*b);
                best = std::max(best,linear_cost+improved);
            }
        }
        return best;
    }

    int first(int v, int t, int r) {
        if (t == 0) return 0;
        int selected = 0;
        for (int k = 1; k <= s; ++k) {
            selected += r-std::max({0,k-2,choose2(k-1)-choose2(s)+r});
        }
        int best = missing;
        for (int y = 1; y <= std::min(t,s*v); ++y) {
            const int linear = s*(r+y+1)-outside;
            const int low = (y+s-1)/s;
            const int high = std::min(v,y);
            const int cost = selected*(t-y) + max_breadth(linear,low,high);
            best = std::max(best,cost+tail(y,t-y));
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

std::pair<int, std::array<int, 5>> upper4(int n) {
    int best = 4 * (n + ceil_log2(n + 1));
    std::array<int, 5> witness{};
    std::vector<int> ranks(n-2);
    std::iota(ranks.begin(), ranks.end(), 2);
    std::stable_sort(ranks.begin(), ranks.end(), [n](int a, int b) {
        return std::abs(3*a-2*n) < std::abs(3*b-2*n);
    });
    for (int d : ranks) {
        const int elementary4 = 2 * n * d * (n - d) + 4 * ceil_log2(n + 1);
        if (elementary4 <= best) continue;
        std::map<int, DepthCounter> depths;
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
                const int allowance4 = 4 * metadata(n, d, t_max, u - t_min, s, delta, r_min);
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
                    const auto raw_allowance4 = 4 * metadata(n, d, t, v, s, delta, fixed_r_min);
                    const auto e2 = base2 + t * (t - 1) + exact_x2(d, u, t, s);
                    for (int r = fixed_r_min; r <= fixed_r_max; ++r) {
                        const int raw = 2*(e2-2*r*r-2*(v-r))-saving4(d,s,delta,r)+raw_allowance4;
                        if (raw <= best) break;
                        int upper = std::min({raw, elementary4, map[s][r] + raw_allowance4});
                        if (n <= 140 && upper > best) {
                            auto& depth = depths.try_emplace(s,n,d,s).first->second;
                            const int base4 = raw - 2 * exact_x2(d,u,t,s);
                            const int improved = base4 + 4 * depth.first(v,t,r);
                            upper = std::min(upper,improved);
                            if (upper > best && r < choose2(s-1)) {
                                const int map_change = static_cast<int>(map_cost(d,s-1,r)) - r*(choose2(d)-r);
                                const int with_map = depth.first_with_map(v,t,r,map_change);
                                upper = std::min(upper,base4+saving4(d,s,delta,r)+4*with_map);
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
    return {best + 4, witness};
}

int main(int argc, char **argv) {
    const int lower = argc > 1 ? std::stoi(argv[1]) : 19;
    const int upper = argc > 2 ? std::stoi(argv[2]) : 336;
    for (int n = lower; n <= upper; ++n) {
        const auto [value, profile] = upper4(n);
        std::cout << n << " " << value;
        for (int coordinate : profile) std::cout << " " << coordinate;
        std::cout << std::endl;
    }
    return 0;
}
