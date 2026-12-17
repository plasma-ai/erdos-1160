#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Matrix = std::array<std::array<int, 6>, 6>;

bool is_involution(const Matrix& change, const std::vector<int>& exponents) {
    const int rank = static_cast<int>(exponents.size());
    for (int row = 0; row < rank; ++row) {
        const int mask = (1 << exponents[row]) - 1;
        for (int column = 0; column < rank; ++column) {
            int square_difference = 2 * change[row][column];
            for (int index = 0; index < rank; ++index) {
                square_difference += change[row][index] * change[index][column];
            }
            if (square_difference & mask) {
                return false;
            }
        }
    }
    return true;
}

int add_residue(int a, int b, const std::vector<int>& exponents) {
    int result = 0;
    int shift = 0;
    for (const int exponent : exponents) {
        const int mask = (1 << exponent) - 1;
        const int sum = ((a >> shift) + (b >> shift)) & mask;
        result |= sum << shift;
        shift += exponent;
    }
    return result;
}

bool image_has_at_most_four(const Matrix& change, const std::vector<int>& exponents) {
    const int rank = static_cast<int>(exponents.size());
    std::array<bool, 256> occupied{};
    std::array<int, 4> image{};
    int size = 1;
    occupied[0] = true;
    for (int column = 0; column < rank; ++column) {
        int generator = 0;
        int shift = 0;
        for (int row = 0; row < rank; ++row) {
            generator |= change[row][column] << shift;
            shift += exponents[row];
        }
        const int old_size = size;
        for (int multiple = generator; !occupied[multiple];
             multiple = add_residue(multiple, generator, exponents)) {
            if (size + old_size > 4) {
                return false;
            }
            for (int index = 0; index < old_size; ++index) {
                const int value = add_residue(image[index], multiple, exponents);
                occupied[value] = true;
                image[size++] = value;
            }
        }
    }
    return true;
}

void count_restricted(const std::vector<int>& exponents) {
    const int rank = static_cast<int>(exponents.size());
    std::vector<std::array<int, 3>> variables;
    for (int row = 0; row < rank; ++row) {
        for (int column = 0; column < rank; ++column) {
            const int minimum = std::max(
                exponents[row] - exponents[column], row >= column ? 1 : 0);
            for (int position = minimum; position < exponents[row]; ++position) {
                variables.push_back({row, column, position});
            }
        }
    }
    Matrix change{};
    const uint64_t size = uint64_t{1} << variables.size();
    uint64_t involutions = 0;
    uint64_t small_image = 0;
    for (uint64_t step = 0; step < size; ++step) {
        if (step) {
            const auto [row, column, position] = variables[__builtin_ctzll(step)];
            change[row][column] ^= 1 << position;
        }
        if (is_involution(change, exponents)) {
            ++involutions;
            small_image += image_has_at_most_four(change, exponents);
        }
    }
    for (int exponent : exponents) {
        std::cout << exponent;
    }
    std::cout << ' ' << size << ' ' << involutions << ' ' << small_image << std::endl;
}

void restricted_partitions(int remaining, int minimum, std::vector<int>& exponents) {
    if (remaining == 0) {
        count_restricted(exponents);
        return;
    }
    if (exponents.size() == 6) {
        return;
    }
    for (int part = minimum; part <= remaining; ++part) {
        exponents.push_back(part);
        restricted_partitions(remaining - part, part, exponents);
        exponents.pop_back();
    }
}

int main() {
    std::vector<int> exponents;
    restricted_partitions(8, 1, exponents);
}
