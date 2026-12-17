#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <fstream>
#include <tuple>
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
    bool elementary;
    static constexpr int missing = std::numeric_limits<int>::min();
    std::vector<int> values;

    DepthCounter(int n, int d, int rank, bool elementary_layers)
        : s(rank), outside(choose2(d-rank)), stride(n+1),
          elementary(elementary_layers), values(stride*stride, missing) {}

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
                const int lead = std::min(s*b*(x+y-b+1),available*y);
                best = std::max(best,base+lead-outside*b);
            }
        }
        return best;
    }

    int first(int v, int t, int r, int map_change = 0) {
        if (t == 0) return std::min(0,map_change);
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

                const int lead = std::min(s*b*(r+y-b+1),(s*r-defining)*y);
                const int change = std::min(0,map_change+outside*b);
                best = std::max(best,base+lead-outside*b+change);
            }
        }
        return best;
    }
};

std::map<std::tuple<int,int,int>,int> incidence;
int map_cost(int d,int s,int r) {
    const auto match = incidence.find({d,s,r});
    return match == incidence.end() ? r*(choose2(d)-r) : match->second;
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

std::pair<int, std::array<int, 5>> upper4(int n, int d) {
    if (d == 1 || d == n) return {0, {}};
    int best = 4 * n;
    std::array<int, 5> witness{};
    {
        const int elementary4 = 2 * n * d * (n-d);
        std::map<std::pair<int,bool>, DepthCounter> depths;
        for (int u = n-d; u >= 1; --u) {
            const int delta = n - d - u;
            const int base2 = d * d * u + d * u + 2 * (d - 1) * delta;
            for (int s = 2; s <= d && s - 1 <= u; ++s) {
                const int r_min = s - 1;
                const int t_max = u - r_min;
                const int t_min = std::max(0, u - choose2(s) - choose2(delta));
                const int allowance4 = 4 * metadata(n, d, t_max, u - t_min, s, delta, r_min);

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
                        int upper = std::min(raw, elementary4);
                        if (n <= 140 && upper > best) {
                            const bool elementary = delta <= 1;
                            auto& depth = depths.try_emplace(std::pair{s, elementary}, n, d, s, elementary).first->second;
                            const int base4 = raw - 2 * exact_x2(d,u,t,s);
                            const int first = depth.first(v,t,r);
                            if (first == DepthCounter::missing) continue;
                            const int improved = base4 + 4 * first;
                            upper = std::min(upper,improved);
                            if (upper > best) {
                                const int change = map_cost(d,s,r) - r*(choose2(d)-r);
                                if (change < 0) {
                                    const int z = std::max(0,d-s-delta);
                                    const int with_map = depth.first(v,t,r,change);
                                    const int without_mult = base4+saving4(d,s,delta,r);
                                    int each = 0;
                                    for (int q=0; q<=z; ++q) {
                                        const int reduced = std::min(first-s*r*q,with_map);
                                        each = std::max(each,without_mult+4*(reduced-(z-q)*(z-q)+2));
                                    }
                                    upper=std::min(upper,each+4*ceil_log2(z+1));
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
    return {std::min(best + 4, 2 * n * d * (n-d)), witness};
}

int main(int argc, char **argv) {
    const int lower = argc > 1 ? std::stoi(argv[1]) : 19;
    const int upper = argc > 2 ? std::stoi(argv[2]) : 59;
    if (argc>3) {
        std::ifstream input(argv[3]);
        int d,s,r,val;
        while(input>>d>>s>>r>>val) incidence[{d,s,r}]=val;
    }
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
