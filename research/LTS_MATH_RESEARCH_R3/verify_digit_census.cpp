// Verify a complete affine-orbit classification with integer certificates.
// Usage: verify_digit_census p k certificates.txt < candidate-orbits.txt
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint64_t;
void check(bool condition, const char* what) {
    if (!condition) throw std::runtime_error(what);
}
Count binomial(int n, int k) {
    Count result=1;
    for(int i=1;i<=k;i++) result=result*(n+1-i)/i;
    return result;
}
struct AffineTable {
    int p; Mask full;
    std::vector<std::array<Mask,1024>> scales;
    explicit AffineTable(int prime) : p(prime), full((Mask(1)<<p)-1), scales(p) {
        for(int a=1;a<p;a++) for(int block=0;block<4;block++) for(int m=1;m<256;m++) {
            int j=8*block+std::countr_zero(static_cast<unsigned>(m));
            scales[a][block*256+m]=scales[a][block*256+(m&(m-1))] | (j<p ? Mask(1)<<((a*j)%p) : 0);
        }
    }
    template<class F> void orbit(Mask mask,F visit) const {
        for(int a=1;a<p;a++) {
            Mask v=0; for(int i=0;i<4;i++) v |= scales[a][256*i+((mask>>(8*i))&255)];
            for(int b=0;b<p;b++) {visit(v);v=((v<<1)&full)|(v>>(p-1));}
        }
    }
};
struct Certificates {
    std::array<std::vector<Mask>,256> upper;
    std::set<Mask> good, obstruction;
    int positiveRelations=0;
    void load(const char *path,const AffineTable &table) {
        std::ifstream file(path); check(bool(file),"certificate file");
        std::string line;
        while(std::getline(file,line)) {
            std::istringstream in(line); char kind; int p;
            check(bool(in>>kind>>p),"certificate header");
            if(p!=table.p) continue;
            if(kind=='C') {
                int rows; check(bool(in>>rows) && 0<rows && rows<=p+1,"cycle row count");
                Mask support=0; std::vector<std::int64_t> delta(p);
                for(int j=0;j<rows;j++) {
                    int a,d,t; check(bool(in>>a>>d>>t),"cycle row");
                    check(0<=a && a<p && 0<d && d<p && 0<t && t<=100000000,"cycle range");
                    for(int i=0;i<4;i++) {
                        int z=(a+i*d)%p;
                        support |= Mask(1)<<z;
                        delta[z] += ((i==0||i==3) ? t : -t);
                    }
                }
                for(auto n:delta) check(n==0,"unbalanced cycle");
                positiveRelations++;
                table.orbit(support,[&](Mask m){obstruction.insert(m);});
            } else {
                check(kind=='G',"certificate kind");
                Mask m; check(bool(in>>m) && m<=table.full && good.insert(m).second,"good mask");
                std::vector<std::int64_t> f(p);
                for(auto &v:f) check(bool(in>>v) && -100000000<=v && v<=100000000,"separator");
                for(int a=0;a<p;a++) for(int d=1;d<p;d++) {
                    std::array<int,4> z{}; Mask row=0;
                    for(int i=0;i<4;i++) {z[i]=(a+i*d)%p;row|=Mask(1)<<z[i];}
                    if((m&row)==row) check(f[z[0]]+f[z[3]]>f[z[1]]+f[z[2]],"nonpositive separation");
                }
            }
            std::string extra;check(!(in>>extra),"extra column");
        }
        for(auto m:obstruction) {
            Mask low=m&255, spare=255^low;
            for(Mask sub=spare;;sub=(sub-1)&spare) {
                upper[low|sub].push_back(m>>8);
                if(!sub) break;
            }
        }
        // Smaller required supports usually answer more quickly.
        for(auto &v:upper) std::sort(v.begin(),v.end(),[](Mask a,Mask b){return std::popcount(a)<std::popcount(b);});
    }
    bool blocked(Mask m) const {
        for(Mask hi:upper[m&255]) if(((m>>8)&hi)==hi) return true;
        return false;
    }
};

int main(int argc,char**argv) {
    check(argc==4,"p k certificates");
    int p=std::stoi(argv[1]), k=std::stoi(argv[2]);
    check((p==23||p==29||p==31) && 0<k && k<p,"prime and size");
    AffineTable table(p); Certificates cert; cert.load(argv[3],table);
    Mask m=0, previous=0; Count mass=0, orbits=0, goodMass=0, goodOrbits=0;
    while(std::cin>>m) {
        check(previous<m && m<=table.full && std::popcount(m)==k,"representative order or size");
        previous=m; unsigned fixes=0;
        table.orbit(m,[&](Mask im){check(m<=im,"noncanonical representative");fixes+=im==m;});
        check(fixes && p*(p-1)%fixes==0,"stabilizer");
        Count multiplicity=p*(p-1)/fixes;
        bool good=cert.good.count(m);
        check(good!=cert.blocked(m),"coverage or incompatible certificates");
        mass+=multiplicity;orbits++;
        if(good) {goodOrbits++;goodMass+=multiplicity;}
    }
    check(std::cin.eof(),"noninteger representative");
    check(mass==binomial(p,k),"incomplete orbit mass");
    std::cout<<p<<' '<<k<<' '<<mass<<' '<<orbits<<' '<<goodMass<<' '<<goodOrbits<<' '<<cert.positiveRelations<<' '<<cert.obstruction.size()<<'\n';
}
