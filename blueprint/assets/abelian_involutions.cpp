#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Matrix = std::array<std::array<int, 7>, 7>;

bool is_involution(const Matrix& change, const std::vector<int>& exponents) {
    const int rank = static_cast<int>(exponents.size());
    for (int i = 0; i < rank; ++i) {
        const int mask = (1 << exponents[i]) - 1;
        for (int j = 0; j < rank; ++j) {
            int square = 2 * change[i][j];
            for (int k = 0; k < rank; ++k) {
                square += change[i][k] * change[k][j];
            }
            if (square & mask) {
                return false;
            }
        }
    }
    return true;
}

void count(const std::vector<int>& exponents) {
    const int rank = static_cast<int>(exponents.size());
    std::vector<std::array<int, 3>> variables;
    for (int i = 0; i < rank; ++i) {
        for (int j = 0; j < rank; ++j) {
            const int minimum = std::max(exponents[i] - exponents[j], i >= j ? 1 : 0);
            for (int position = minimum; position < exponents[i]; ++position) {
                variables.push_back({i, j, position});
            }
        }
    }
    Matrix change{};
    const uint64_t size = uint64_t{1} << variables.size();
    uint64_t involutions = 0;
    for (uint64_t step = 0; step < size; ++step) {
        if (step) {
            const auto [i, j, position] = variables[__builtin_ctzll(step)];
            change[i][j] ^= 1 << position;
        }
        if (is_involution(change, exponents)) {
            ++involutions;
        }
    }
    for (int exponent : exponents) {
        std::cout << exponent;
    }
    std::cout << ' ' << size << ' ' << involutions << '\n';
}

void partitions(int remaining, int minimum, std::vector<int>& exponents) {
    if (remaining == 0) {
        count(exponents);
        return;
    }
    for (int part = minimum; part <= remaining; ++part) {
        exponents.push_back(part);
        partitions(remaining - part, part, exponents);
        exponents.pop_back();
    }
}

int main() {
    for (int order_exponent : {6, 7}) {
        std::vector<int> exponents;
        partitions(order_exponent, 1, exponents);
    }
}
