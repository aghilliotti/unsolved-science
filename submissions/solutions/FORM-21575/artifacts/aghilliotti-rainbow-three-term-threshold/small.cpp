#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Search {
    int n, cap;
    std::vector<int> color, count;
    std::uint64_t nodes = 0;

    bool run(int pos, int used) {
        ++nodes;
        if (pos == n) return true;
        std::vector<std::pair<int,int>> unequal;
        for (int d = 1; 2*d <= pos; ++d) {
            int a = color[pos - 2*d], b = color[pos - d];
            if (a != b) unequal.emplace_back(a,b);
        }
        for (int next = 0; next <= used; ++next) {
            if (count[next] == cap) continue;
            bool allowed = true;
            for (auto [a,b] : unequal) {
                if (next != a && next != b) { allowed = false; break; }
            }
            if (!allowed) continue;
            color[pos] = next;
            ++count[next];
            if (run(pos+1, used + (next == used))) return true;
            --count[next];
        }
        return false;
    }
};

int main(int argc, char** argv) {
    int max_n = argc > 1 ? std::atoi(argv[1]) : 20;
    for (int n = 1; n <= max_n; ++n) {
        int q = n == 1 ? 1 : (8*(n-1)+16)/17 + (n%17 == 3 || n%17 == 5);
        if (n == 8 || n == 16) --q;
        Search s{n, q-1, std::vector<int>(n), std::vector<int>(n+1)};
        bool found = s.run(0,0);
        std::cout << n << ' ' << q << ' ' << s.nodes << ' ' << (found ? "POSSIBLE" : "UNSAT");
        if (found) { for (int c : s.color) std::cout << ' ' << c; }
        std::cout << std::endl;
    }
}
