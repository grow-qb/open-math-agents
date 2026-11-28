// Exact largest three-free subset of each supplied interval extremizer.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using Mask = std::uint64_t;
struct Solver {
    std::vector<Mask> edges;
    Mask best = 0;
    std::uint64_t nodes = 0;
    explicit Solver(const std::vector<int>& points) {
        for (int i=0; i<(int)points.size(); ++i)
            for (int j=i+1; j<(int)points.size(); ++j) {
                int z = 2*points[j]-points[i];
                auto k = std::lower_bound(points.begin()+j+1, points.end(), z);
                if (k != points.end() && *k == z)
                    edges.push_back((Mask(1)<<i)|(Mask(1)<<j)|(Mask(1)<<(k-points.begin())));
            }
    }
    void search(Mask live) {
        ++nodes;
        int size = std::popcount(live);
        if (size <= std::popcount(best)) return;
        Mask packing = 0, pending = 0;
        int count = 0, degrees[64]{};
        for (auto edge : edges) {
            if ((edge & live) != edge) continue;
            if (!(packing & edge)) {
                packing |= edge;
                if (size - ++count <= std::popcount(best)) return;
            }
            for (Mask z=edge; z; z &= z-1) ++degrees[std::countr_zero(z)];
            pending = edge;
        }
        if (!pending) { best = live; return; }
        int score = -1;
        for (auto edge : edges) if ((edge & live) == edge) {
            int value=0;
            for (Mask z=edge; z; z &= z-1) value += degrees[std::countr_zero(z)];
            if (score < value) { score = value; pending = edge; }
        }
        int vertex[3]{}, k=0;
        for (Mask z=pending; z; z &= z-1) vertex[k++] = std::countr_zero(z);
        std::sort(vertex, vertex+3, [&](int a,int b) { return degrees[a]>degrees[b]; });
        for (int v:vertex) search(live ^ (Mask(1)<<v));
    }
};
int main() {
    int n,t;
    std::string encoded;
    while (std::cin >> n >> t >> encoded) {
        std::vector<int> points;
        std::istringstream in(encoded);
        std::string field;
        while (std::getline(in,field,',')) points.push_back(std::stoi(field));
        if (points.size()>=63 || !std::is_sorted(points.begin(),points.end())) return 2;
        Solver solver(points);
        if ((int)solver.edges.size()!=t) return 3;
        solver.search((Mask(1)<<points.size())-1);
        std::cout<<n<<'\t'<<t<<'\t'<<std::popcount(solver.best)<<'\t'<<encoded<<'\t';
        bool first=true;
        for (int i=0;i<(int)points.size();++i) if(solver.best & (Mask(1)<<i)) {
            if (!first) std::cout << ',';
            std::cout << points[i];
            first=false;
        }
        std::cout<<'\t'<<solver.nodes<<'\n';
    }
}
