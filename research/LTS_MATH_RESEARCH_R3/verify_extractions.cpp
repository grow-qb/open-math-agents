// Independent upper-bound check by deciding whether a subset of size k+1
// exists. Visit the vertices in increasing numerical order. Taking the next
// vertex removes all future completions with an earlier selected vertex.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Mask = std::uint64_t;

struct ExtensionSearch {
    std::vector<std::vector<std::pair<Mask,Mask>>> completions;
    std::vector<Mask> triples;

    explicit ExtensionSearch(const std::vector<int>& points) : completions(points.size()) {
        for (unsigned i=0; i<points.size(); ++i) {
            for (unsigned j=i+1; j<points.size(); ++j) {
                auto value = 2*points[j]-points[i];
                auto it = std::lower_bound(points.begin()+j+1, points.end(), value);
                if (it == points.end() || *it != value) continue;
                Mask first = Mask{1} << i;
                Mask last = Mask{1} << (it-points.begin());
                completions[j].emplace_back(first, last);
                triples.push_back(first | (Mask{1} << j) | last);
            }
        }
    }

    bool exists(Mask chosen, Mask left, int needed) const {
        if (needed == 0) return true;
        int capacity = std::popcount(left);
        if (capacity < needed) return false;
        Mask unused = left;
        for (Mask triple : triples) {
            if ((triple & unused) == triple) {
                unused ^= triple;
                if (--capacity < needed) return false;
            }
        }
        unsigned i = std::countr_zero(left);
        Mask first = Mask{1} << i;
        left ^= first;
        Mask next = left;
        for (auto [previous, completion] : completions[i])
            if (chosen & previous) next &= ~completion;
        return exists(chosen | first, next, needed-1) || exists(chosen, left, needed);
    }
};

int main() {
    int n, triples, alpha;
    std::string encoded, witness;
    std::uint64_t nodes, count=0;
    while (std::cin >> n >> triples >> alpha >> encoded >> witness >> nodes) {
        std::vector<int> points;
        std::istringstream in(encoded);
        std::string token;
        while (std::getline(in,token,',')) points.push_back(std::stoi(token));
        if (points.size()>=63 || !std::is_sorted(points.begin(),points.end())) return 2;
        ExtensionSearch search(points);
        if (static_cast<int>(search.triples.size()) != triples) return 3;
        if (search.exists(0,(Mask{1} << points.size())-1,alpha+1)) {
            std::cerr << "larger subset at " << n << " in " << encoded << '\n';
            return 4;
        }
        ++count;
    }
    std::cout << count << " independent upper bounds passed\n";
}
