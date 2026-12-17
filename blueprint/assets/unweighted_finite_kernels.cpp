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
                        if (n <= 140 && upper > best && t > 0) {
                            auto& depth = depths.try_emplace(s,n,d,s).first->second;
                            const int improved = raw + 4 * depth.first(v,t,r) - 2 * exact_x2(d,u,t,s);
                            upper = std::min(upper,improved);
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
