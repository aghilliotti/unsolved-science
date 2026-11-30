
#include <iostream>

using exact = __int128_t;

// In the checked range n < 2^8, scale < 2^32 and target < 2^40.
// Since t <= (n-a-1)(a-1), the edge term a(a+1)+2(leaves+t)
// is at most n(n-1), hence x < 2^41. After the x > clique guard,
// the first numerator term has magnitude < 2^82 * 2^42 = 2^124.
// The second and third terms have magnitude < 2^113 and < 2^104.
// The final numerator has magnitude < 2^125, within signed 128 bits.
// Each expression that remains in machine int is bounded by 2^17.
int main() {
    const exact quantum = exact(1) << 24;
    long long profiles = 0;
    int n;
    long long target_input;
    while (std::cin >> n >> target_input) {
        if (n < 3 || n > 255) return 2;
        const exact target(target_input);
        if (target < 0 || target > exact(n) * n * quantum) return 3;
        const exact scale = n * quantum;
        const exact scale_squared = scale * scale;
        const exact scale_cubed = scale_squared * scale;
        for (int a = 2; a < n; ++a) {
            const int leaves = n - a - 1;
            const int right = leaves * (a - 1);
            const exact base = target + (a * (a + 1) + 2 * leaves) * quantum;
            const exact clique = a * scale;
            for (int t = 1; t <= right; ++t) {
                const exact x = base + 2 * t * quantum;
                if (x <= clique) return 4;
                // Multiplying the trace margin by the positive denominator:
                // scale^2*(x+scale), and using the proved E dichotomy.
                exact numerator =
                    (x * (x - clique) - t * scale_squared) * (x + scale) -
                    leaves * (x + (1 - a) * scale) * scale_squared;
                if (t % (a - 1) != 0) numerator += (a - 2) * scale_cubed;
                ++profiles;
                if (numerator <= 0) std::cout << n << ' ' << a << ' ' << t << '\n';
            }
        }
    }
    std::cout << "profiles " << profiles << '\n';
}
