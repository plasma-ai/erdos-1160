#include <array>
#include <iostream>
#include <vector>

using Word = unsigned __int128;
using Matrix = std::vector<Word>;

int first_bit(Word value) {
    auto low = static_cast<unsigned long long>(value);
    if (low) {
        return __builtin_ctzll(low);
    }
    return 64 + __builtin_ctzll(static_cast<unsigned long long>(value >> 64));
}

Word apply_to(const Matrix &matrix, Word vector) {
    Word result = 0;
    while (vector) {
        result ^= matrix[first_bit(vector)];
        vector &= vector - 1;
    }
    return result;
}

int rank_of(const Matrix &matrix) {
    std::array<Word, 128> pivots{};
    int rank = 0;
    for (Word column : matrix) {
        while (column) {
            int pivot = first_bit(column);
            if (!pivots[pivot]) {
                pivots[pivot] = column;
                ++rank;
                break;
            }
            column ^= pivots[pivot];
        }
    }
    return rank;
}

int main() {
    std::ios::sync_with_stdio(false);
    int dimension, polynomial_count;
    while (std::cin >> dimension >> polynomial_count) {
        std::vector<int> linear_columns(dimension);
        for (int &column : linear_columns) {
            std::cin >> column;
        }
        int quadratic_dimension = dimension * (dimension + 1) / 2;
        if (quadratic_dimension > 128) {
            return 1;
        }
        auto square = [&](int vector) {
            Word result = vector;
            int position = dimension;
            for (int i = 0; i < dimension; ++i) {
                for (int j = i + 1; j < dimension; ++j, ++position) {
                    if ((vector & (1 << i)) && (vector & (1 << j))) {
                        result |= Word(1) << position;
                    }
                }
            }
            return result;
        };

        Matrix quadratic;
        for (int column : linear_columns) {
            quadratic.push_back(square(column));
        }
        for (int i = 0; i < dimension; ++i) {
            for (int j = i + 1; j < dimension; ++j) {
                quadratic.push_back(square(linear_columns[i] ^ linear_columns[j])
                                    ^ quadratic[i] ^ quadratic[j]);
            }
        }

        for (int index = 0; index < polynomial_count; ++index) {
            int polynomial;
            std::cin >> polynomial;
            int degree = 31 - __builtin_clz(polynomial);
            Matrix primary(quadratic_dimension);
            for (int i = 0; i < quadratic_dimension; ++i) {
                Word unit = Word(1) << i;
                Word value = unit;
                for (int j = degree - 1; j >= 0; --j) {
                    value = apply_to(quadratic, value);
                    if ((polynomial >> j) & 1) {
                        value ^= unit;
                    }
                }
                primary[i] = value;
            }
            Matrix power = primary;
            int previous_rank = quadratic_dimension;
            for (int rank = rank_of(power); rank < previous_rank; rank = rank_of(power)) {
                if ((previous_rank - rank) % degree) {
                    return 1;
                }
                std::cout << (previous_rank - rank) / degree << ',';
                previous_rank = rank;
                for (Word &column : power) {
                    column = apply_to(primary, column);
                }
            }
            std::cout << ';';
        }
        std::cout << '\n';
    }
}
