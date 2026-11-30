// Exhaust every 3-by-3 matrix over the four monotone chain maps.
// The integer encodes entries in row-major order, two bits each.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Code = std::uint32_t;

constexpr int mul[4][4] = {
    {0,0,0,0},
    {0,0,0,1},
    {0,1,2,2},
    {0,1,2,3},
};

int cell(Code a, int n, int i, int j) {
    return (a >> (2 * (n*i+j))) & 3;
}

Code times(Code a, Code b, int n) {
    Code c=0;
    for(int i=0;i<n;++i)
        for(int j=0;j<n;++j) {
            int x=0;
            for(int k=0;k<n;++k)
                x=std::max(x,mul[cell(a,n,i,k)][cell(b,n,k,j)]);
            c|=static_cast<Code>(x) << (2*(n*i+j));
        }
    return c;
}

bool le(Code a, Code b, int n) {
    for(int i=0;i<n*n;++i)
        if (((a>>(2*i))&3)>((b>>(2*i))&3)) return false;
    return true;
}

int main(int argc, char** argv) {
    if (argc!=2) return 1;
    const int n=std::stoi(argv[1]);
    if (n<2 || n>3) return 2;
    const Code total=Code{1}<<(2*n*n);
    int maximum=0;
    Code best=0;
    std::vector<unsigned> histogram(1);
    for(Code a=0;a<total;++a) {
        std::vector<Code> powers{a};
        // Determinism makes the powers periodic from the first repeated value.
        for (;;) {
            const Code next=times(powers.back(),a,n);
            const auto rep=std::find(powers.begin(),powers.end(),next);
            if (rep!=powers.end()) {
                powers.push_back(next);
                break;
            }
            powers.push_back(next);
        }
        // The comparison witnessed by that repetition occurs by the start
        // of the cycle. At each earlier exponent the list covers all possible
        // later values, so scanning it gives the exact least positive index.
        int k=0;
        for (bool found=false; !found; ++k) {
            for (int q=k+1; q<(int)powers.size();++q) {
                if (le(powers[q], powers[k],n)) {
                    found=true;
                    break;
                }
            }
        }
        if(k>maximum) {
            maximum=k;
            best=a;
            histogram.resize(k+1);
        }
        ++histogram[k];
    }
    std::cout << "maximum " << maximum << ", best matrix " << best << ", histogram ";
    for(auto x : histogram) std::cout << x << ' ';
    std::cout << '\n';
    if (n == 2 && maximum != 2) return 3;
    if (n == 3 && (maximum != 5 ||
        histogram != std::vector<unsigned>{0,65716,139644,39996,12450,4338})) return 3;
}
