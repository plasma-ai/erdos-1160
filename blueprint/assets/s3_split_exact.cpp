#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>
#include <vector>

#include <gmpxx.h>

using Integer = mpz_class;
using Counts = std::array<Integer, 2>;

const Integer zero = 0;
std::vector<Integer> powers{1};
std::vector<Integer> linear_orders{1};
std::map<std::array<int, 2>, Integer> gaussian_cache;

const Integer& power(int exponent) {
    if (exponent < 0) {
        throw std::runtime_error("Negative exponent");
    }
    while (static_cast<int>(powers.size()) <= exponent) {
        powers.push_back(powers.back() << 1);
    }
    return powers[exponent];
}

const Integer& gaussian(int dimension, int width) {
    if (width < 0 || width > dimension) {
        return zero;
    }
    width = std::min(width, dimension - width);
    const std::array<int, 2> key{dimension, width};
    const auto found = gaussian_cache.find(key);
    if (found != gaussian_cache.end()) {
        return found->second;
    }
    Integer value = 1;
    for (int step = 1; step <= width; ++step) {
        value *= power(dimension - step + 1) - 1;
        const Integer divisor = power(step) - 1;
        mpz_divexact(value.get_mpz_t(), value.get_mpz_t(), divisor.get_mpz_t());
    }
    return gaussian_cache.emplace(key, std::move(value)).first->second;
}

const Integer& linear_order(int rank) {
    while (static_cast<int>(linear_orders.size()) <= rank) {
        const int next = linear_orders.size();
        Integer value = (power(next) - 1) * linear_orders.back();
        value <<= next - 1;
        linear_orders.push_back(std::move(value));
    }
    return linear_orders[rank];
}

int pairs(int value) {
    return value * (value - 1) / 2;
}

Integer invariant_subspaces(int dimension, int reflection, int width, int own_rank) {
    Integer count = gaussian(reflection, own_rank)
                  * gaussian(dimension - reflection - own_rank, width - 2 * own_rank);
    count <<= std::max(0, own_rank * (dimension - reflection - width + own_rank));
    return count;
}

struct Module {
    int fixed;
    int moving;
    int reflection;
    int two_part;
    Integer odd_part;
};

struct Partition {
    int rank;
    int largest;
    Integer flags;
};

void generate_partitions(int remaining, int minimum, std::vector<int>& pieces,
                         std::vector<Partition>& result) {
    if (remaining == 0) {
        int previous = pieces.size();
        Integer flags = 1;
        for (int stop = pieces.size(); stop > 0;) {
            const int part = pieces[stop - 1];
            int start = stop - 1;
            while (start > 0 && pieces[start - 1] == part) {
                --start;
            }
            const int width = previous - (stop - start);
            flags *= gaussian(previous, width);
            previous = width;
            stop = start;
        }
        result.push_back({static_cast<int>(pieces.size()), pieces.empty() ? 0 : pieces.back(),
                          std::move(flags)});
        return;
    }
    for (int next = minimum; next <= remaining; ++next) {
        pieces.push_back(next);
        generate_partitions(remaining - next, next, pieces, result);
        pieces.pop_back();
    }
}

struct Tables {
    std::vector<std::vector<Module>> modules;
    std::vector<std::vector<Partition>> partitions;
    std::vector<std::vector<Integer>> partition_flags;

    explicit Tables(int maximum)
        : modules(maximum + 1), partitions(maximum + 1),
          partition_flags(maximum + 1, std::vector<Integer>(maximum + 1)) {
        std::vector<int> pieces;
        for (int width = 0; width <= maximum; ++width) {
            generate_partitions(width, 1, pieces, partitions[width]);
            for (const auto& partition : partitions[width]) {
                partition_flags[width][partition.rank] += partition.flags;
            }
            // Only full lifts of exponent at most eight need the individual types.
            auto& types = partitions[width];
            types.erase(std::remove_if(types.begin(), types.end(), [](const Partition& type) {
                return type.largest > 3;
            }), types.end());
            for (int moving = 0; moving <= width / 2; ++moving) {
                const int fixed = width - 2 * moving;
                for (int reflection = 0; reflection <= fixed / 2; ++reflection) {
                    const int trivial = fixed - 2 * reflection;
                    Integer automorphisms = linear_order(trivial) * linear_order(reflection)
                                          * linear_order(moving);
                    const int two_part = mpz_scan1(automorphisms.get_mpz_t(), 0);
                    automorphisms >>= two_part;
                    modules[width].push_back({fixed, moving, reflection,
                                              two_part + reflection * reflection + 2 * reflection * trivial,
                                              std::move(automorphisms)});
                }
            }
        }
    }
};

struct Profile {
    int cls;
    int first;
    int exponent;
    Counts count{};
};

using Level = std::vector<Profile>;
using Slack = std::vector<Level>;

struct ProfileIndex {
    int stride;
    std::vector<int> entries;

    explicit ProfileIndex(const Slack& profiles)
        : stride(profiles.size() + 2), entries(stride * stride * profiles.size(), -1) {
        for (int k = 0; k < static_cast<int>(profiles.size()); ++k) {
            for (int index = 0; index < static_cast<int>(profiles[k].size()); ++index) {
                const auto& profile = profiles[k][index];
                entries[k * stride * stride + profile.cls * stride + profile.first] = index;
            }
        }
    }

    int at(int k, int cls, int first) const {
        return entries[k * stride * stride + cls * stride + first];
    }
};

struct Action {
    int dimension;
    int moving;
    int reflection;
    int fixed;
    int fixed_quadratics;
    int moving_quadratics;
    int quadratic_reflection;

    Action(int d, int a, int j)
        : dimension(d), moving(a), reflection(j), fixed(d - 2 * a),
          fixed_quadratics(fixed * (fixed + 1) / 2 + a * a),
          moving_quadratics(fixed * a + a * (a + 1) / 2),
          quadratic_reflection(j * (fixed - j) + pairs(a)) {}
};

struct Dimensions {
    int fixed;
    int moving;
    int reflection;
};

std::vector<Dimensions> relative_dimensions(const Action& action, int slack, const Profile& profile) {
    std::vector<Dimensions> points;
    const int loss = slack + profile.first;
    for (int b = 0; b <= std::min(action.moving_quadratics, loss / 2); ++b) {
        const int fixed_loss = loss - 2 * b;
        const int reflection = std::max(0, action.quadratic_reflection - fixed_loss);
        const int fixed = std::max({0, action.fixed_quadratics - fixed_loss, 2 * reflection});
        const int moving = action.moving_quadratics - b;
        if (fixed + 2 * moving <= profile.exponent) {
            points.push_back({profile.exponent - 2 * moving, moving, reflection});
            const int maximum_moving = (profile.exponent - fixed) / 2;
            points.push_back({profile.exponent - 2 * maximum_moving, maximum_moving, reflection});
        }
    }
    return points;
}

int module_exponent(const Action& action, const std::vector<Dimensions>& points,
                    int fixed, int moving, int reflection) {
    const int fiber = action.fixed - 2 * action.reflection + 1;
    const int trivial = fixed - 2 * reflection;
    int maximum = -1;
    for (const auto& point : points) {
        const int value = (fixed - reflection) * point.fixed + moving * point.moving
                        + trivial * (fiber - point.reflection);
        maximum = std::max(maximum, value);
    }
    return maximum;
}

Counts abelian_split(const Tables& tables, const Action& action, int slack) {
    const int f = action.fixed;
    const int a = action.moving;
    const int j = action.reflection;
    const int d = action.dimension;
    if (slack == 0) {
        return {power(f - j), 0};
    }
    if (slack == 1) {
        return {(power(f - j) - 1) << (2 * f - j + 1), 0};
    }
    Counts totals{};
    for (int taller = 1; taller <= std::min(slack, d); ++taller) {
        const Integer& flags = tables.partition_flags[slack][taller];
        const int width = d - taller;
        for (int b = 0; b <= a; ++b) {
            const int fixed = width - 2 * b;
            if (fixed < 0 || fixed > f) {
                continue;
            }
            Integer choices = 0;
            for (int rank = 0; rank <= std::min(j, fixed / 2); ++rank) {
                choices += invariant_subspaces(f, j, fixed, rank);
            }
            totals[b < a] += flags * choices * gaussian(a, b);
        }
    }
    for (auto& total : totals) {
        total <<= d * slack + f - j + slack;
    }
    return totals;
}

Counts class_two_split(const Action& action, int k, bool ignore_reflection) {
    Counts kernels{};
    const int reflection = ignore_reflection ? 0 : action.quadratic_reflection;
    for (int b = 0; b <= std::min(k / 2, action.moving_quadratics); ++b) {
        const int width = k - 2 * b;
        Integer fixed = 0;
        for (int rank = 0; rank <= std::min(width / 2, reflection); ++rank) {
            fixed += invariant_subspaces(action.fixed_quadratics, reflection, width, rank);
        }
        kernels[b > 0] += gaussian(action.moving_quadratics, b) * fixed;
    }
    for (auto& kernel : kernels) {
        kernel <<= (action.fixed + action.moving + 1) * k + action.fixed - action.reflection;
    }
    return kernels;
}

struct Cohomology {
    std::vector<Dimensions> points;
    std::array<int, 2> simple;
    std::vector<std::vector<int>> exponents;
};

Counts layer_multiplier(const Tables& tables, const Action& action, Cohomology& cohomology,
                        int slack, int width, int rank_limit) {
    Counts total{};
    if (cohomology.simple[0] < 0) {
        return total;
    }
    const int remainder = std::max(cohomology.simple[0], (cohomology.simple[1] + 1) / 2);
    Integer choices;
    for (const auto& partition : tables.partitions[width]) {
        const int rank = partition.rank;
        if (partition.largest > 1 + slack / 2 || (rank_limit != 0 && rank_limit != rank)) {
            continue;
        }
        if (rank >= static_cast<int>(cohomology.exponents.size())) {
            cohomology.exponents.resize(rank + 1);
        }
        auto& exponents = cohomology.exponents[rank];
        const auto& modules = tables.modules[rank];
        if (exponents.empty()) {
            for (const auto& module : modules) {
                exponents.push_back(module_exponent(action, cohomology.points, module.fixed,
                                                    module.moving, module.reflection));
            }
        }
        const int excess = width - rank;
        for (int module_index = 0; module_index < static_cast<int>(modules.size()); ++module_index) {
            const auto& module = modules[module_index];
            const int shift = rank * excess + exponents[module_index] + excess * remainder - module.two_part;
            if (shift >= 0) {
                mpz_mul_2exp(choices.get_mpz_t(), partition.flags.get_mpz_t(), shift);
            } else {
                mpz_fdiv_q_2exp(choices.get_mpz_t(), partition.flags.get_mpz_t(), -shift);
            }
            if (module.odd_part != 1) {
                mpz_tdiv_q(choices.get_mpz_t(), choices.get_mpz_t(), module.odd_part.get_mpz_t());
            }
            total[module.moving > 0] += choices;
        }
    }
    return total;
}

void extend(Counts& total, const Counts& old, const Counts& layer) {
    total[0] += old[0] * layer[0];
    total[1] += old[0] * layer[1] + old[1] * (layer[0] + layer[1]);
}

bool empty(const Counts& counts) {
    return counts[0] == 0 && counts[1] == 0;
}

void extend_chief(Counts& total, const Counts& old, int exponent, bool moving) {
    if (exponent < 0 || empty(old)) {
        return;
    }
    if (moving) {
        total[1] += (old[0] + old[1]) << exponent;
    } else {
        for (int type = 0; type < 2; ++type) {
            total[type] += old[type] << exponent;
        }
    }
}

struct Peak {
    Integer count{};
    std::array<int, 6> coordinates{};
};

void accumulate_slack_counts(const Tables& tables, const Action& action, int slack, Slack& profiles,
                  const ProfileIndex& index,
                  std::vector<Integer>& totals, bool derived_only, bool collapse_reflections,
                  std::vector<Peak>& peaks) {
    std::vector<std::vector<Cohomology>> cohomology(profiles.size());
    std::map<std::array<int, 4>, Counts> layer_cache;
    const int weight = collapse_reflections ? action.fixed / 2 + 1 : 1;
    for (int k = 0; k < static_cast<int>(profiles.size()); ++k) {
        auto& level = profiles[k];
        for (auto& profile : level) {
            auto points = relative_dimensions(action, slack, profile);
            const std::array<int, 2> simple{
                module_exponent(action, points, 1, 0, 0),
                module_exponent(action, points, 0, 1, 0),
            };
            cohomology[k].push_back({std::move(points), simple, {}});
            if (k == 0) {
                profile.count = abelian_split(tables, action, slack);
                if (derived_only) {
                    profile.count[0] += profile.count[1];
                    profile.count[1] = 0;
                }
            } else {
                Counts chief{};
                for (int width = 1; width <= std::min(2, k); ++width) {
                    const int old_k = k - width;
                    const int first_minimum = profile.cls == 2 ? std::max(0, profile.first - width)
                                                               : profile.first;
                    for (int cls = profile.cls - 1; cls <= profile.cls; ++cls) {
                        for (int first = first_minimum; first <= profile.first; ++first) {
                            const int i = index.at(old_k, cls, first);
                            if (i >= 0) {
                                extend_chief(chief, profiles[old_k][i].count,
                                             cohomology[old_k][i].simple[width - 1], width == 2);
                            }
                        }
                    }
                }
                if (profile.cls == 2 && slack == 0) {
                    const auto direct = class_two_split(action, k, collapse_reflections);
                    for (int type = 0; type < 2; ++type) {
                        chief[type] = std::min(chief[type], direct[type]);
                    }
                } else if (slack <= 5) {
                    const int old_cls = profile.cls - 1;
                    const int old_first = old_cls >= 2 ? profile.first : 0;
                    Counts total{};
                    for (int width = 1; width <= k - old_first; ++width) {
                        const int old_k = k - width;
                        const int i = index.at(old_k, old_cls, old_first);
                        if (i >= 0 && !empty(profiles[old_k][i].count)) {
                            const int rank_limit = profile.cls == 2 ? profile.first : 0;
                            const std::array<int, 4> key{
                                old_first, profiles[old_k][i].exponent, width, rank_limit
                            };
                            auto entry = layer_cache.find(key);
                            if (entry == layer_cache.end()) {
                                auto layer = layer_multiplier(
                                    tables, action, cohomology[old_k][i], slack, width, rank_limit
                                );
                                entry = layer_cache.emplace(key, std::move(layer)).first;
                            }
                            extend(total, profiles[old_k][i].count, entry->second);
                        }
                    }
                    for (int type = 0; type < 2; ++type) {
                        chief[type] = std::min(chief[type], total[type]);
                    }
                }
                profile.count = std::move(chief);
            }
            const int n = action.dimension + slack + k;
            totals[n] += weight * profile.count[1];
            if (!peaks.empty() && weight * profile.count[1] > peaks[n].count) {
                peaks[n].count = weight * profile.count[1];
                peaks[n].coordinates = {slack, action.moving, action.reflection,
                                        k, profile.cls, profile.first};
            }
        }
    }
}

int main(int argc, char** argv) {
    bool derived_only = false;
    bool print_peak = false;
    bool collapse_reflections = false;
    for (int i = 1; i < argc; ++i) {
        const std::string_view argument(argv[i]);
        if (argument == "--derived") {
            derived_only = true;
        } else if (argument == "--peak") {
            print_peak = true;
        } else if (argument == "--collapse-reflections") {
            collapse_reflections = true;
        } else {
            throw std::runtime_error("Invalid option");
        }
    }
    int lower, upper;
    if (!(std::cin >> lower >> upper) || lower < 2 || upper < lower) {
        throw std::runtime_error("Invalid order range");
    }
    powers.reserve(upper * (upper + 1) / 2 + 1);
    linear_orders.reserve(upper + 1);
    const Tables tables(upper - 2);
    int rank, rank_upper;
    while (std::cin >> rank) {
        if (!(std::cin >> rank_upper) || rank < 2 || rank_upper < std::max(rank, lower)
            || rank_upper > upper) {
            throw std::runtime_error("Invalid rank");
        }
        std::vector<Integer> totals(upper + 1);
        std::vector<Peak> peaks(print_peak ? upper + 1 : 0);
        for (int slack = 0; slack <= rank_upper - rank; ++slack) {
            Slack profiles(rank_upper - rank - slack + 1);
            for (auto& level : profiles) {
                int size;
                if (!(std::cin >> size) || size < 1) {
                    throw std::runtime_error("Missing profile level");
                }
                for (int i = 0; i < size; ++i) {
                    Profile profile{};
                    if (!(std::cin >> profile.cls >> profile.first >> profile.exponent)) {
                        throw std::runtime_error("Missing profile");
                    }
                    level.push_back(std::move(profile));
                }
            }
            const ProfileIndex index(profiles);
            for (int a = 1; a <= rank / 2; ++a) {
                const int maximum_j = collapse_reflections ? 0 : (rank - 2 * a) / 2;
                for (int j = 0; j <= maximum_j; ++j) {
                    accumulate_slack_counts(tables, Action(rank, a, j), slack, profiles, index, totals,
                                 derived_only, collapse_reflections, peaks);
                }
            }
        }
        for (int n = std::max(lower, rank); n <= rank_upper; ++n) {
            std::cout << n + 3 << ' ' << rank << ' ' << totals[n] << '\n';
            if (print_peak) {
                std::cerr << "peak " << n + 3 << ' ' << rank;
                for (const int coordinate : peaks[n].coordinates) {
                    std::cerr << ' ' << coordinate;
                }
                signed long exponent;
                const double mantissa = mpz_get_d_2exp(&exponent, peaks[n].count.get_mpz_t());
                std::cerr << ' ' << mantissa << ' ' << exponent << '\n';
            }
        }
        std::cout.flush();
    }
}
