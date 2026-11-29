// Exact dynamic programming over four-free subsets of [0,n). Integer comparisons only.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
struct State {
    std::uint8_t smallest, largest, triples, independence;
};
struct Record {
    std::int64_t numerator=0, denominator=1;
    Mask set=0;
    void consider(std::int64_t a, std::int64_t b, Mask witness) {
        if (a*denominator>numerator*b) {
            numerator=a; denominator=b; set=witness;
        }
    }
    void print() const { std::cout << '\t' << numerator << '/' << denominator << '\t' << set; }
};
int cube(int x) { return x*x*x; }

int main(int argc, char** argv) {
    int n=argc>1 ? std::atoi(argv[1]) : 24;
    if (n<1 || n>28) return 2;
    std::vector<State> dp(Mask{1}<<n);
    Record least_size_ratio, relative_ratio, worst_min_degree, greatest_shrink;
    std::int64_t count=0, shrink_count=0, ties=0;
    std::cout << "N\tfour_free\tproper_min_exists\tdifferent_min_sizes\tmax_a3_over_Ns2\twitness\tmax_a3_over_Nbeta2\twitness\tmax_t_over_s\twitness\tmax_a_over_s\twitness\n";
    for (int width=1;width<=n;++width) {
        for (Mask a=Mask{1}<<(width-1); a<(Mask{1}<<width); ++a) {
            if ((a&(a-1)) && !dp[a&(a-1)].smallest) continue;
            int t=0;
            Mask edge=0;
            bool four_free=true;
            for (int d=1;2*d<width;++d) {
                Mask starts=a&(a>>d)&(a>>(2*d));
                if (3*d<width && (starts&(a>>(3*d)))) { four_free=false; break; }
                t+=std::popcount(starts);
                if (!edge && starts) {
                    auto first=starts&-starts;
                    edge=first|(first<<d)|(first<<(2*d));
                }
            }
            if (!four_free) continue;
            ++count;
            int size=std::popcount(a), low=size, high=size, t_low=t, beta=edge?0:size;
            for (Mask left=a;left;left&=left-1) {
                Mask vertex=left&-left;
                State child=dp[a^vertex];
                if (vertex&edge) beta=std::max(beta,int(child.independence));
                if (!child.smallest) continue;
                int s=child.smallest;
                auto lhs=(s+child.triples)*cube(low), rhs=(low+t_low)*cube(s);
                if (lhs<rhs) { low=s; high=child.largest; t_low=child.triples; }
                else if (lhs==rhs) {
                    high=std::max(high,int(child.largest));
                    if (s<low) { low=s; t_low=child.triples; }
                }
            }
            if (t_low>255) return 3;
            dp[a]={std::uint8_t(low),std::uint8_t(high),std::uint8_t(t_low),std::uint8_t(beta)};
            if (low<size) ++shrink_count;
            if (low!=high) ++ties;
            int span=width-std::countr_zero(a);
            least_size_ratio.consider(cube(size),span*low*low,a);
            relative_ratio.consider(cube(size),span*beta*beta,a);
            // At fixed minimum cost, t/s = cost*s^2 - 1 is increasing in s.
            worst_min_degree.consider((low+t_low)*high*high-cube(low),cube(low),a);
            greatest_shrink.consider(size,low,a);
        }
        std::cout << width << '\t' << count << '\t' << shrink_count << '\t' << ties;
        least_size_ratio.print(); relative_ratio.print(); worst_min_degree.print(); greatest_shrink.print();
        std::cout << std::endl;
    }
}
