#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>

int choose2(int n) { return n * (n - 1) / 2; }

int ceil_log2(int n) {
    int exponent = 0;
    for (int power = 1; power < n; power *= 2) ++exponent;
    return exponent;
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

bool check(int n, int first_rank, int last_rank) {
    const auto target54 = 4LL * n * n * n + 12LL * n * n - 78LL * n - 180;
    for (int d = first_rank; d <= last_rank; ++d) {
        for (int u = 1; d + u <= n; ++u) {
            const int delta = n - d - u;
            const int base2 = d * d * u + d * u + 2 * (d - 1) * delta + d * d + 2 * d * (n - d) + 26;
            for (int s = 2; s <= d && choose2(s - 1) <= u; ++s) {
                const int r_min = std::max(1, choose2(s - 1));
                const int t_max = u - r_min;
                const int t_min = std::max(0, u - choose2(s) - choose2(delta));
                if (t_min > t_max) continue;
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
                const int allowance4 = 4 * metadata(n, d, t_max, u - t_min, s, delta, r_min);
                if (27LL * (2 * upper_e2 - saving4(d, s, delta, r_min) + allowance4) <=
                    2 * target54) continue;

                for (int t = t_min; t <= t_max; ++t) {
                    const int v = u - t;
                    const int r = std::max(r_min, v - choose2(delta));
                    if (r > choose2(s)) continue;
                    const int e = v - r;
                    const int upper2 = base2 - 2 * r * r - 2 * e + t * (t - 1) + exact_x2(d, u, t, s);
                    const int fixed_allowance4 = 4 * metadata(n, d, t, v, s, delta, r_min);
                    const auto lhs = 27LL * (2 * upper2 - saving4(d, s, delta, r) + fixed_allowance4);
                    if (lhs > 2 * target54) return false;
                }
            }
        }
    }
    return true;
}

int main() {
    for (int n = 95; n < 529; ++n) {
        if (!check(n, (5 * n + 7) / 8, 67 * n / 100)) {
            std::cerr << "Intermediate-rank count fails at exponent " << n << ".\n";
            return 1;
        }
    }
    for (int n = 265; n < 529; ++n) {
        if (!check(n, 67 * n / 100 + 1, (2 * n + 4) / 3)) {
            std::cerr << "Higher-rank count fails at exponent " << n << ".\n";
            return 1;
        }
    }
    std::cout << "Checked intermediate ranks at every exponent 95 through 528.\n";
    std::cout << "Checked the remaining higher ranks at every exponent 265 through 528.\n";
}
