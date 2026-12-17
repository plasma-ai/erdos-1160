#define main unweighted_finite_kernels_main
#include <unweighted_finite_kernels.cpp>
#undef main

int upper_rank4(int n, int d) {
    if (d == 1 || d == n) return 0;
    int best = 4 * n;
    std::map<int, DepthCounter> depths;
    for (int u = 1; u <= n - d; ++u) {
        const int delta = n - d - u;
        const int base2 = d * d * u + d * u + 2 * (d - 1) * delta;
        for (int s = 2; s <= d && s - 1 <= u; ++s) {
            const int t_min = std::max(0, u - choose2(s) - choose2(delta));
            const int t_max = u - s + 1;
            for (int t = t_min; t <= t_max; ++t) {
                const int v = u - t;
                const int r_min = std::max(s - 1, v - choose2(delta));
                const int r_max = std::min(choose2(s), v);
                if (r_min > r_max) continue;
                const int allowance4 = 4 * metadata(n, d, t, v, s, delta, r_min);
                const int e2 = base2 + t * (t - 1) + exact_x2(d, u, t, s);
                for (int r = r_min; r <= r_max; ++r) {
                    const int raw = 2 * (e2 - 2 * r * r - 2 * (v - r))
                                    - saving4(d, s, delta, r) + allowance4;
                    int upper = std::min(raw, map_bound4(n, d, s, r) + allowance4);
                    if (upper > best && t > 0) {
                        auto& depth = depths.try_emplace(s, n, d, s).first->second;
                        const int improved = raw + 4 * depth.first(v, t, r)
                                                 - 2 * exact_x2(d, u, t, s);
                        upper = std::min(upper, improved);
                    }
                    best = std::max(best, upper);
                }
            }
        }
    }
    // The allowance includes all nonabelian profiles. Add the abelian terms.
    return std::min(best + 4, 2 * n * d * (n - d));
}

int main(int argc, char **argv) {
    const int upper = argc > 1 ? std::stoi(argv[1]) : 77;
    for (int n = 1; n <= upper; ++n) {
        for (int d = 1; d <= n; ++d) {
            std::cout << n << ' ' << d << ' ' << upper_rank4(n, d) << '\n';
        }
    }
}
