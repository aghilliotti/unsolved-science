#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

constexpr int prime = 4093;

static int inverse(int a) {
    int value = 1;
    for (int power = prime - 2; power; power /= 2) {
        if (power % 2) value = value * a % prime;
        a = a * a % prime;
    }
    return value;
}

static void add_multiple(std::uint16_t* row, const std::uint16_t* pivot, int size, int multiplier) {
    int j = 0;
#if defined(__AVX2__)
    const auto base_mask = _mm256_set1_epi16(4095);
    const auto p_less_one = _mm256_set1_epi16(prime - 1);
    const auto p = _mm256_set1_epi16(prime);
    const auto q = _mm256_set1_epi16(multiplier);
    for (; j + 16 <= size; j += 16) {
        const auto entry = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(pivot + j));
        const auto old = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(row + j));
        const auto lo = _mm256_mullo_epi16(entry, q);
        const auto hi = _mm256_mulhi_epu16(entry, q);
        const auto quotient = _mm256_or_si256(_mm256_srli_epi16(lo, 12), _mm256_slli_epi16(hi, 4));
        // Reduction uses 4096 == 3 (mod prime).
        const auto first = _mm256_add_epi16(_mm256_and_si256(lo, base_mask),
                              _mm256_add_epi16(quotient, _mm256_slli_epi16(quotient, 1)));
        const auto top = _mm256_srli_epi16(first, 12);
        const auto second = _mm256_add_epi16(_mm256_and_si256(first, base_mask),
                              _mm256_add_epi16(top, _mm256_slli_epi16(top, 1)));
        const auto added = _mm256_add_epi16(old, second);
        const auto once = _mm256_sub_epi16(added, _mm256_and_si256(p, _mm256_cmpgt_epi16(added, p_less_one)));
        const auto twice = _mm256_sub_epi16(once, _mm256_and_si256(p, _mm256_cmpgt_epi16(once, p_less_one)));
        _mm256_storeu_si256(reinterpret_cast<__m256i*>(row + j), twice);
    }
#endif
    for (; j < size; ++j) row[j] = (row[j] + pivot[j] * multiplier) % prime;
}

int main() {
    int d, degree;
    while (std::cin >> d >> degree) {
        const int columns = (d + 1) * (degree + 1);
        const int rows = columns - 1;
        std::vector<int> values(rows + d + 1);
        for (int i = 1; i <= rows + d; ++i) {
            if (!(std::cin >> values[i]) || values[i] < 0 || values[i] >= prime) return 2;
        }
        std::vector<std::uint16_t> matrix(rows * columns);
        for (int j = 0; j < rows; ++j) {
            const int n = j + 1;
            int power = 1;
            for (int exponent = 0; exponent <= degree; ++exponent) {
                for (int k = 0; k <= d; ++k)
                    matrix[j * columns + k * (degree + 1) + exponent] = values[n + k] * power % prime;
                power = power * n % prime;
            }
        }
        int rank = 0;
        for (int c = 0; c < columns && rank < rows; ++c) {
            int chosen = rank;
            while (chosen < rows && !matrix[chosen * columns + c]) ++chosen;
            if (chosen == rows) continue;
            auto* pivot = matrix.data() + rank * columns;
            if (chosen != rank) std::swap_ranges(pivot, pivot + columns, matrix.data() + chosen * columns);
            int reciprocal = prime - inverse(pivot[c]);
            for (int row = rank + 1; row < rows; ++row) {
                auto* entry = matrix.data() + row * columns + c;
                if (!*entry) continue;
                int multiplier = *entry * reciprocal % prime;
                add_multiple(entry, pivot + c, columns - c, multiplier);
                assert(*entry == 0);
            }
            ++rank;
        }
        std::cout << "d=" << d << " degree=" << degree << " rank mod " << prime << " = " << rank
                  << " out of " << columns << " columns" << std::endl;
        if (rank != columns - 1) return 1;
    }
}
