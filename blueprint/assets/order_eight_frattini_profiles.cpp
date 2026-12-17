#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

using IntegerMatrix = std::array<std::array<int, 2>, 2>;
using BinaryMatrix = std::uint64_t;
using Columns = std::array<std::array<int, 8>, 8>;
using Profile = std::tuple<int, int, int>;

BinaryMatrix product(BinaryMatrix left, BinaryMatrix right,
                     int rows, int inner, int columns) {
    BinaryMatrix result = 0;
    const auto inner_mask = (1ULL << inner) - 1;
    const auto column_mask = (1ULL << columns) - 1;
    for (int row = 0; row < rows; ++row) {
        auto active = (left >> (inner * row)) & inner_mask;
        while (active) {
            const int index = std::countr_zero(active);
            result ^= ((right >> (columns * index)) & column_mask) << (columns * row);
            active &= active - 1;
        }
    }
    return result;
}

std::vector<std::uint64_t> unitriangular_ranks(int dimension) {
    std::vector<std::uint64_t> counts(dimension + 1);
    counts[0] = 1;
    for (int size = 0; size < dimension; ++size) {
        std::vector<std::uint64_t> next(dimension + 1);
        for (int rank = 0; rank <= size / 2; ++rank) {
            const auto image = 1ULL << rank;
            const auto kernel = 1ULL << (size - rank);
            next[rank] += counts[rank] * image;
            next[rank + 1] += counts[rank] * (kernel - image);
        }
        counts.swap(next);
    }
    return counts;
}

int image_log(Columns columns, const std::vector<int>& exponents) {
    int result = 0;
    const int width = static_cast<int>(exponents.size());
    for (int row = 0; row < width; ++row) {
        const int modulus = 1 << exponents[row];
        int pivot = -1;
        int valuation = exponents[row];
        for (int j = 0; j < width; ++j) {
            const auto value = static_cast<unsigned>(columns[j][row]);
            if (std::countr_zero(value) < valuation) {
                pivot = j;
                valuation = std::countr_zero(value);
            }
        }
        if (pivot < 0) {
            continue;
        }
        const int log_order = exponents[row] - valuation;
        const int order = 1 << log_order;
        result += log_order;
        const int value = columns[pivot][row];
        for (int j = 0; j < width; ++j) {
            if (j == pivot || !columns[j][row]) {
                continue;
            }
            int multiple = 1;
            while ((multiple * value) % modulus != columns[j][row]) {
                ++multiple;
            }
            for (int i = row; i < width; ++i) {
                columns[j][i] = (columns[j][i] - multiple * columns[pivot][i])
                                & ((1 << exponents[i]) - 1);
            }
        }
        for (int i = row; i < width; ++i) {
            columns[pivot][i] = (order * columns[pivot][i]) & ((1 << exponents[i]) - 1);
        }
    }
    return result;
}

Profile profile(const IntegerMatrix& change, BinaryMatrix upper,
                BinaryMatrix lower, BinaryMatrix low_change,
                const std::vector<int>& exponents, int high, int low) {
    const int width = high + low;
    Columns minus{};
    for (int i = 0; i < width; ++i) {
        for (int j = 0; j < width; ++j) {
            if (i < high && j < high) {
                minus[j][i] = change[i][j];
            } else if (i < high) {
                minus[j][i] = ((upper >> (i * low + j - high)) & 1)
                              << (exponents[i] - 1);
            } else if (j < high) {
                minus[j][i] = (lower >> ((i - high) * high + j)) & 1;
            } else {
                minus[j][i] = (low_change >> ((i - high) * low + j - high)) & 1;
            }
        }
    }
    auto torsion = minus;
    auto plus = minus;
    for (int j = 0; j < high; ++j) {
        plus[j][j] = (plus[j][j] + 2) & ((1 << exponents[j]) - 1);
        for (int i = 0; i < width; ++i) {
            torsion[j][i] = (torsion[j][i] << (exponents[j] - 1))
                            & ((1 << exponents[i]) - 1);
        }
    }
    return {width - image_log(torsion, exponents), image_log(minus, exponents),
            image_log(plus, exponents)};
}

std::map<Profile, std::uint64_t> count_profiles(std::vector<int> exponents, int low) {
    const int high = static_cast<int>(exponents.size());
    std::vector<std::array<int, 3>> bits;
    for (int row = 0; row < high; ++row) {
        for (int column = 0; column < high; ++column) {
            const int first = std::max(exponents[row] - exponents[column], row >= column ? 1 : 0);
            for (int position = first; position < exponents[row]; ++position) {
                bits.push_back({row, column, position});
            }
        }
    }
    const auto low_counts = unitriangular_ranks(low);
    exponents.resize(high + low, 1);
    IntegerMatrix change{};
    std::map<Profile, std::uint64_t> counts;
    for (std::uint64_t step = 0; step < (1ULL << bits.size()); ++step) {
        if (step) {
            const auto [row, column, position] = bits[std::countr_zero(step)];
            change[row][column] ^= 1 << position;
        }
        BinaryMatrix on_quotient = 0;
        BinaryMatrix on_torsion = 0;
        BinaryMatrix square = 0;
        bool allowed = true;
        for (int row = 0; row < high && allowed; ++row) {
            const int torsion = 1 << (exponents[row] - 1);
            for (int column = 0; column < high; ++column) {
                int value = 2 * change[row][column];
                for (int j = 0; j < high; ++j) {
                    value += change[row][j] * change[j][column];
                }
                if (value & (torsion - 1)) {
                    allowed = false;
                    break;
                }
                const int position = row * high + column;
                on_quotient |= static_cast<BinaryMatrix>(change[row][column] & 1) << position;
                on_torsion |= static_cast<BinaryMatrix>(
                    ((change[row][column] << (exponents[column] - 1)) & torsion) != 0
                ) << position;
                square |= static_cast<BinaryMatrix>((value & torsion) != 0) << position;
            }
        }
        if (!allowed) {
            continue;
        }
        for (int rank = 0; rank <= low / 2; ++rank) {
            BinaryMatrix low_change = 0;
            for (int row = 0; row < rank; ++row) {
                low_change |= 1ULL << (row * low + low - rank + row);
            }
            std::vector<BinaryMatrix> upper;
            std::vector<BinaryMatrix> lower;
            for (BinaryMatrix block = 0; block < (1ULL << (high * low)); ++block) {
                if (product(on_torsion, block, high, high, low)
                        == product(block, low_change, high, low, low)) {
                    upper.push_back(block);
                }
                if (product(low_change, block, low, low, high)
                        == product(block, on_quotient, low, high, high)) {
                    lower.push_back(block);
                }
            }
            for (const auto b : upper) {
                for (const auto c : lower) {
                    if (product(b, c, high, low, high) == square) {
                        counts[profile(change, b, c, low_change, exponents, high, low)] += low_counts[rank];
                    }
                }
            }
        }
    }
    return counts;
}

int main() {
    for (const auto& [exponents, low, expected] : {
            std::tuple{std::vector{3}, 7, 38264832ULL},
            std::tuple{std::vector{2, 3}, 5, 36691968ULL}}) {
        std::uint64_t total = 0;
        for (const auto& [profile, count] : count_profiles(exponents, low)) {
            const auto [fixed, minus, plus] = profile;
            std::cout << low << ' ' << fixed << ' ' << minus << ' ' << plus << ' ' << count << '\n';
            total += count;
        }
        assert(total == expected);
    }
}
