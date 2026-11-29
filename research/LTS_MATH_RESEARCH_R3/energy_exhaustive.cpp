// Exhaust every four-progression-free subset of a short integer interval.
// The deletion recurrence for the three-free independence number is exact.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
int main(int argc, char** argv) {
    if (argc!=2) throw std::runtime_error("usage: energy_exhaustive N");
    const int n=std::atoi(argv[1]);
    if (n<1 || n>29) throw std::runtime_error("N must be in [1,29]");
    const Mask limit=Mask{1}<<n;
    std::vector<std::uint8_t> independence(limit,0);
    std::uint64_t count=0;
    int best_energy=0, best_denominator=1, last_n=0;
    Mask best=0;
    for (Mask s=1; s<limit; ++s) {
        int width=std::bit_width(s);
        if (width!=last_n && last_n) {
            std::cout<<last_n<<'\t'<<count<<'\t'<<best_energy<<'\t'<<best_denominator<<'\t'<<best<<std::endl;
        }
        last_n=width;
        Mask tail=s&(s-1);
        if (tail && !independence[tail]) continue;
        Mask triple=0;
        bool free=true;
        for (int d=1;2*d<width;++d) {
            Mask starts = s & (s>>d) & (s>>(2*d));
            if (!starts) continue;
            if (3*d<width && (starts & (s>>(3*d)))) {free=false; break;}
            if (!triple) {
                Mask low=starts & -starts;
                triple=low|(low<<d)|(low<<(2*d));
            }
        }
        if (!free) continue;
        ++count;
        int size=std::popcount(s), alpha=size;
        if (triple) {
            alpha=0;
            for (Mask e=triple; e; e&=e-1)
                alpha=std::max(alpha,int(independence[s^(e&-e)]));
        }
        independence[s]=alpha;
        int energy=size*size;
        for (int d=1;d<width;++d) {
            int pairs=std::popcount(s&(s>>d));
            energy+=2*pairs*pairs;
        }
        int den=size*alpha*alpha;
        if (std::int64_t(energy)*best_denominator>std::int64_t(best_energy)*den) {
            best=s;best_energy=energy;best_denominator=den;
        }
    }
    std::cout<<n<<'\t'<<count<<'\t'<<best_energy<<'\t'<<best_denominator<<'\t'<<best<<std::endl;
}
