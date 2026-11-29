#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using Mask = std::uint32_t;
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const int p=std::atoi(argv[1]), k=std::atoi(argv[2]);
    if (p<5 || p>31 || k<1 || k>=p) return 2;
    const Mask limit=Mask(1)<<p, full=limit-1;
    std::vector<std::uint64_t> seen((std::uint64_t(limit)+63)/64);
    std::vector<std::vector<Mask>> scales(p, std::vector<Mask>(4*256,0));
    for(int a=1;a<p;a++) for(int i=0;i<p;i++) for(int b=0;b<256;b++)
        if(b & (1<<(i%8))) scales[a][256*(i/8)+b] |= Mask(1)<<((i*a)%p);
    std::uint64_t total=0, orbits=0;
    for(Mask s=(Mask(1)<<k)-1;s<limit;) {
        total++;
        if(!(seen[s>>6] & (std::uint64_t(1)<<(s%64)))) {
            orbits++;
            std::cout << s << '\n';
            for(int a=1;a<p;a++){
                const auto &tab=scales[a];
                Mask v=tab[s&255]|tab[256+((s>>8)&255)]|tab[512+((s>>16)&255)]|tab[768+(s>>24)];
                for(int b=0;b<p;b++){
                    seen[v>>6] |= std::uint64_t(1)<<(v%64);
                    v=((v<<1)&full)|(v>>(p-1));
                }
            }
        }
        Mask lo=s & -s, hi=s+lo;
        s=hi | ((s^hi)/lo >> 2);
    }
    std::cerr << p << " modulus, " << k << " digits, " << total << " sets, " << orbits << " orbits\n";
}
