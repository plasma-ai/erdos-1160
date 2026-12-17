#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>

using IntegerMatrix = std::array<std::array<int, 5>, 5>;
using BinaryMatrix = std::uint64_t;

BinaryMatrix product(BinaryMatrix left, BinaryMatrix right,
                     int rows, int inner, int columns) {
    BinaryMatrix result = 0;
    const auto inner_mask = (1ULL << inner) - 1;
    const auto column_mask = (1ULL << columns) - 1;
    for (int row = 0; row < rows; ++row) {
        auto active = (left >> (inner * row)) & inner_mask;
        while (active) {
            const int index = __builtin_ctzll(active);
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

std::map<BinaryMatrix, std::uint64_t> product_counts(
        BinaryMatrix on_quotient, BinaryMatrix on_torsion,
        int high, int low, int nilpotent_rank) {
    BinaryMatrix low_change = 0;
    for (int row = 0; row < nilpotent_rank; ++row) {
        low_change |= 1ULL << (row * low + low - nilpotent_rank + row);
    }
    std::vector<BinaryMatrix> upper;
    std::vector<BinaryMatrix> lower;
    for (BinaryMatrix block = 0; block < (1U << (high * low)); ++block) {
        if (product(on_torsion, block, high, high, low)
                == product(block, low_change, high, low, low)) {
            upper.push_back(block);
        }
        if (product(low_change, block, low, low, high)
                == product(block, on_quotient, low, high, high)) {
            lower.push_back(block);
        }
    }
    std::map<BinaryMatrix, std::uint64_t> counts;
    for (const auto upper_block : upper) {
        for (const auto lower_block : lower) {
            ++counts[product(upper_block, lower_block, high, low, high)];
        }
    }
    return counts;
}

std::uint64_t count_for_type(const std::vector<int>& exponents) {
    const int low = std::count(exponents.begin(), exponents.end(), 1);
    const std::vector<int> high_exponents(exponents.begin() + low, exponents.end());
    const int high = static_cast<int>(high_exponents.size());
    if (high == 5) {
        // The unique type is C4^5. Every binary involution lifts to a square-one
        // matrix, by lifting its Jordan blocks with signed diagonal entries.
        const auto counts = unitriangular_ranks(high);
        std::uint64_t total = 0;
        for (int rank = 0; rank <= high / 2; ++rank) {
            const int residual = high - rank;
            total += counts[rank] * (1ULL << (residual * residual + rank * rank));
        }
        return total;
    }
    if (high == 0) {
        const auto counts = unitriangular_ranks(low);
        return std::accumulate(counts.begin(), counts.end(), std::uint64_t{0});
    }
    std::vector<std::array<int, 3>> variables;
    for (int row = 0; row < high; ++row) {
        for (int column = 0; column < high; ++column) {
            const int minimum = std::max(
                high_exponents[row] - high_exponents[column], row >= column ? 1 : 0);
            for (int position = minimum; position < high_exponents[row]; ++position) {
                variables.push_back({row, column, position});
            }
        }
    }
    IntegerMatrix change{};
    using Key = std::tuple<BinaryMatrix, BinaryMatrix, BinaryMatrix>;
    std::map<Key, std::uint64_t> high_counts;
    const std::uint64_t size = 1ULL << variables.size();
    for (std::uint64_t step = 0; step < size; ++step) {
        if (step) {
            const auto [row, column, position] = variables[__builtin_ctzll(step)];
            change[row][column] ^= 1 << position;
        }
        BinaryMatrix on_quotient = 0;
        BinaryMatrix on_torsion = 0;
        BinaryMatrix square = 0;
        bool allowed = true;
        for (int row = 0; row < high && allowed; ++row) {
            const int torsion = 1 << (high_exponents[row] - 1);
            for (int column = 0; column < high; ++column) {
                int square_difference = 2 * change[row][column];
                for (int index = 0; index < high; ++index) {
                    square_difference += change[row][index] * change[index][column];
                }
                if (square_difference & (low == 0 ? 2 * torsion - 1 : torsion - 1)) {
                    allowed = false;
                    break;
                }
                const auto position = row * high + column;
                on_quotient |= static_cast<BinaryMatrix>(change[row][column] & 1) << position;
                on_torsion |= static_cast<BinaryMatrix>(
                    ((change[row][column] << (high_exponents[column] - 1)) & torsion) != 0
                ) << position;
                square |= static_cast<BinaryMatrix>((square_difference & torsion) != 0)
                    << position;
            }
        }
        if (allowed) {
            ++high_counts[{on_quotient, on_torsion, square}];
        }
    }

    const auto low_counts = unitriangular_ranks(low);
    using ProductKey = std::tuple<BinaryMatrix, BinaryMatrix, int>;
    std::map<ProductKey, std::map<BinaryMatrix, std::uint64_t>> cached_products;
    std::uint64_t total = 0;
    for (const auto& [key, count] : high_counts) {
        const auto [on_quotient, on_torsion, square] = key;
        for (int rank = 0; rank <= low / 2; ++rank) {
            const ProductKey product_key{on_quotient, on_torsion, rank};
            auto it = cached_products.find(product_key);
            if (it == cached_products.end()) {
                it = cached_products.emplace(product_key, product_counts(
                    on_quotient, on_torsion, high, low, rank)).first;
            }
            const auto value = it->second.find(square);
            if (value != it->second.end()) {
                total += count * low_counts[rank] * value->second;
            }
        }
    }
    return total;
}

void print_types(int remaining, int minimum, std::vector<int>& exponents) {
    if (!remaining) {
        for (const auto exponent : exponents) {
            std::cout << exponent;
        }
        std::cout << " " << count_for_type(exponents) << '\n';
        return;
    }
    for (int part = minimum; part <= remaining; ++part) {
        exponents.push_back(part);
        print_types(remaining - part, part, exponents);
        exponents.pop_back();
    }
}

int main() {
    std::vector<int> exponents;
    print_types(10, 1, exponents);
}
