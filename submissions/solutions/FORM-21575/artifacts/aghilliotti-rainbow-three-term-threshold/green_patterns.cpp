#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int MaxN = 160;

struct Solver {
    int n, cap;
    std::array<bool, MaxN+1> is_green{};
    std::array<int, MaxN+1> parent{}, weight{};
    std::vector<int> greens;
    // All pairs that complete a 3-AP through the index.
    std::array<std::vector<std::pair<int,int>>, MaxN+1> pairs;
    long long patterns = 0;

    Solver(int size, int k) : n(size), cap(k) {
        for (int a = 1; a <= n; ++a) {
            for (int d = 1; a+2*d <= n; ++d) {
                int b = a+d, c = a+2*d;
                pairs[a].emplace_back(b,c);
                pairs[b].emplace_back(a,c);
                pairs[c].emplace_back(a,b);
            }
        }
    }

    int root(int i) {
        while (i != parent[i]) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }

    void join(int i, int j) {
        i = root(i);
        j = root(j);
        if (i == j) return;
        if (i != 0 && (j == 0 || weight[i] < weight[j])) std::swap(i,j);
        weight[i] += weight[j];
        parent[j] = i;
    }

    bool check_pattern() {
        ++patterns;
        std::iota(parent.begin(), parent.begin()+n+1, 0);
        std::fill_n(weight.begin(),n+1,1);
        weight[0] = 0;
        for (int g : greens) {
            for (int d : {-2,-1,1,2})
                if (g+d >= 1 && g+d <= n) join(0,g+d);
        }
        if (weight[0] > cap) return false;
        for (int g : greens) {
            for (const auto& [a,b] : pairs[g]) {
                if (is_green[a] || is_green[b]) continue;
                join(a,b);
            }
            if (weight[0] > cap) return false;
        }
        std::bitset<MaxN+1> achievable;
        achievable.set(weight[0]);
        for (int i = 1; i <= n; ++i) {
            if (parent[i]==i && !is_green[i]) achievable |= achievable << weight[i];
        }
        int minimum = n - static_cast<int>(greens.size()) - cap;
        for (int r = minimum; r <= cap; ++r) {
            if (achievable.test(r)) return true;
        }
        return false;
    }

    void push(int g) {
        assert(greens.empty() || g-greens.back()>=4);
        assert(!is_green[g]);
        greens.push_back(g);
        is_green[g] = true;
    }

    void pop() {
        is_green[greens.back()] = false;
        greens.pop_back();
    }

    // At most the first and last gaps may be shorter than 21.
    bool boundary_case(int remaining, int prev, bool first_gap) {
        if (!remaining) return check_pattern();
        int minimum_gap = first_gap || remaining == 1 ? 4 : 21;
        int suffix = remaining == 1 ? 0 : 21*(remaining-2)+4;
        for (int g = prev+minimum_gap; g <= n-suffix; ++g) {
            push(g);
            if (boundary_case(remaining-1,g,false)) return true;
            pop();
        }
        return false;
    }

    bool boundary() {
        int need = n-2*cap;
        for (int count = need; 21*count-54 <= n; ++count) {
            for (int first = 1; first+21*count-55 <= n; ++first) {
                push(first);
                if (boundary_case(count-1,first,true)) return true;
                pop();
            }
        }
        return false;
    }

    bool tail(int need, int limit, int first) {
        if (!need && check_pattern()) return true;
        if (!limit) return false;
        for (int a = first; a<=n; ++a) {
            push(a);
            if (tail(std::max(0,need-1),limit-1,a+4)) return true;
            pop();
        }
        return false;
    }

    bool prefix_case(int remaining, int first, int need, int max_b) {
        if (!remaining) {
            std::array<int,2> predecessors{};
            int second_latest = 0;
            for (int g : greens) {
                if (predecessors[g%2]) second_latest = g;
                predecessors[g%2] = g;
            }
            int last_left = greens.back();
            assert(second_latest>0);
            int min_b = std::max(2*last_left-2,(n+second_latest)/2);
            if (min_b > max_b || min_b == n) return false;
            return tail(need,2,std::max(last_left+4,min_b+2));
        }
        int max_green = (max_b+2)/2 - 4*(remaining-1);
        for (int g = first; g <= max_green; ++g) {
            push(g);
            if (prefix_case(remaining-1,g+4,need,max_b)) return true;
            pop();
        }
        return false;
    }

    bool prefix() {
        int minimum = n-2*cap;
        for (int count = std::max(3,minimum-2); 20*count<=8*cap-3*n+40; ++count) {
            int max_b = std::min(n-1,4*cap-n-8*count+16);
            if (prefix_case(count,1,std::max(0,minimum-count),max_b)) return true;
        }
        return false;
    }
};

int periodic_cap(int n) {
    const std::array<int,17> period{2,0,0,1,0,1,1,1,0,0,1,1,1,0,1,0,0};
    int answer=n;
    for (int shift=0; shift<17; ++shift) {
        std::array<int,3> counts{};
        for (int i=0; i<n; ++i) ++counts[period[(i+shift)%17]];
        answer=std::min(answer,*std::max_element(counts.begin(),counts.end()));
    }
    return answer;
}

int main(int argc, char** argv) {
    for (int j=1; j<argc; ++j) {
        int n=std::stoi(argv[j]), cap=periodic_cap(n)-1;
        assert(23 <= n && n <= MaxN && n-2*cap>=3);
        Solver s(n,cap);
        bool feasible = s.boundary();
        long long boundary_count=s.patterns;
        if (!feasible) feasible=s.prefix();
        std::cout << n << ' ' << cap << ' ' << boundary_count << ' ' << s.patterns-boundary_count
                  << ' ' << (feasible ? "POSSIBLE" : "UNSAT");
        if (feasible) for (int g : s.greens) std::cout << ' ' << g;
        std::cout << std::endl;
    }
}
