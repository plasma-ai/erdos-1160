#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

using Matrix = std::uint64_t;

Matrix multiply(Matrix left, Matrix right, int rows, int inner, int columns) {
    Matrix result = 0;
    const Matrix inner_mask = (1ULL << inner) - 1;
    const Matrix column_mask = (1ULL << columns) - 1;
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

int reduce(int vector, const std::array<int, 10>& basis, int width) {
    for (int bit = width - 1; bit >= 0; --bit) {
        if (vector & (1 << bit)) {
            if (!basis[bit]) {
                return vector;
            }
            vector ^= basis[bit];
        }
    }
    return vector;
}

using Profile = std::tuple<int, int, int>;

Profile profile(const std::array<int, 9>& n, Matrix b, Matrix c, Matrix d, int high, int low) {
    const int width = high + low;
    std::array<int, 10> basis{};
    int rank = 0;
    for (int j = 0; j < width; ++j) {
        int column = 0;
        for (int i = 0; i < high; ++i) {
            const auto bit = j < high ? n[i * high + j] & 1 : (b >> (i * low + j - high)) & 1;
            column |= bit << i;
        }
        if (j >= high) {
            for (int i = 0; i < low; ++i) {
                column |= ((d >> (i * low + j - high)) & 1) << (high + i);
            }
        }
        const int remainder = reduce(column, basis, width);
        if (remainder) {
            basis[std::bit_width(static_cast<unsigned>(remainder)) - 1] = remainder;
            ++rank;
        }
    }

    int minus = 0;
    int plus = 0;
    const int high_mask = (1 << high) - 1;
    for (int v = 0; v <= high_mask; ++v) {
        int odd_bits = 0;
        int target = 0;
        for (int i = 0; i < high; ++i) {
            int value = 0;
            for (int j = 0; j < high; ++j) {
                if (v & (1 << j)) {
                    value += n[i * high + j];
                }
            }
            odd_bits |= (value & 1) << i;
            target |= ((value >> 1) & 1) << i;
        }
        if (odd_bits) {
            continue;
        }
        for (int i = 0; i < low; ++i) {
            const auto row = (c >> (i * high)) & high_mask;
            target |= (std::popcount(row & v) & 1) << (high + i);
        }
        minus += reduce(target, basis, width) == 0;
        plus += reduce(target ^ v, basis, width) == 0;
    }
    assert(std::has_single_bit(static_cast<unsigned>(minus)));
    assert(std::has_single_bit(static_cast<unsigned>(plus)));
    const int minus_rank = high + rank - (std::bit_width(static_cast<unsigned>(minus)) - 1);
    const int plus_rank = high + rank - (std::bit_width(static_cast<unsigned>(plus)) - 1);
    return {width - rank, minus_rank, plus_rank};
}

std::map<Profile, std::uint64_t> count_profiles(int high) {
    const int low = 10 - 2 * high;
    const auto low_counts = unitriangular_ranks(low);
    std::vector<std::pair<int, int>> bits;
    for (int row = 0; row < high; ++row) {
        for (int column = 0; column < high; ++column) {
            for (int position = row >= column; position < 2; ++position) {
                bits.emplace_back(row * high + column, position);
            }
        }
    }
    std::array<int, 9> n{};
    std::map<Profile, std::uint64_t> counts;
    for (std::uint64_t step = 0; step < (1ULL << bits.size()); ++step) {
        if (step) {
            const auto [index, position] = bits[std::countr_zero(step)];
            n[index] ^= 1 << position;
        }
        Matrix n_binary = 0;
        Matrix square = 0;
        for (int row = 0; row < high; ++row) {
            for (int column = 0; column < high; ++column) {
                const int index = row * high + column;
                int value = 2 * n[index];
                for (int j = 0; j < high; ++j) {
                    value += n[row * high + j] * n[j * high + column];
                }
                if (value & 1) {
                    square = ~0ULL;
                    break;
                }
                n_binary |= static_cast<Matrix>(n[index] & 1) << index;
                square |= static_cast<Matrix>((value >> 1) & 1) << index;
            }
            if (square == ~0ULL) {
                break;
            }
        }
        if (square == ~0ULL) {
            continue;
        }
        for (int rank = 0; rank <= low / 2; ++rank) {
            Matrix low_change = 0;
            for (int row = 0; row < rank; ++row) {
                low_change |= 1ULL << (row * low + low - rank + row);
            }
            std::vector<Matrix> upper;
            std::vector<Matrix> lower;
            for (Matrix block = 0; block < (1ULL << (high * low)); ++block) {
                if (multiply(n_binary, block, high, high, low)
                        == multiply(block, low_change, high, low, low)) {
                    upper.push_back(block);
                }
                if (multiply(low_change, block, low, low, high)
                        == multiply(block, n_binary, low, high, high)) {
                    lower.push_back(block);
                }
            }
            for (const auto b : upper) {
                for (const auto c : lower) {
                    if (multiply(b, c, high, low, high) == square) {
                        counts[profile(n, b, c, low_change, high, low)] += low_counts[rank];
                    }
                }
            }
        }
    }
    return counts;
}

int main() {
    for (int high = 1; high <= 3; ++high) {
        for (const auto& [profile, count] : count_profiles(high)) {
            const auto [fixed_rank, minus_log, plus_log] = profile;
            std::cout << high << ' ' << fixed_rank << ' ' << minus_log << ' ' << plus_log
                      << ' ' << count << '\n';
        }
    }
}
