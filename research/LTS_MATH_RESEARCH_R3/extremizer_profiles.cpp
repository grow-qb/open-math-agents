// Enumerate interval four-free extremizers. All pruning bounds are bounds on
// disjoint intervals, or on all available vertices inside each short block.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned __int128;
constexpr int block_size = 12;

int popcount(Mask mask) {
    return std::popcount(static_cast<std::uint64_t>(mask))
         + std::popcount(static_cast<std::uint64_t>(mask >> 64));
}

Mask bit(int index) { return Mask{1} << index; }

std::array<int, 1 << block_size> block_capacity() {
    std::array<int, 1 << block_size> bounds{};
    for (int m = 1; m < (1 << block_size); ++m) {
        int x = std::bit_width(static_cast<unsigned>(m)) - 1;
        bool free = true;
        for (int d = 1; 3*d <= x && free; ++d) {
            for (int a = 0; a+3*d <= x; ++a) {
                unsigned edge = (1u << a) | (1u << (a+d)) | (1u << (a+2*d)) | (1u << (a+3*d));
                if ((m & edge) == edge) { free = false; break; }
            }
        }
        if (free) bounds[m] = std::popcount(static_cast<unsigned>(m));
        else for (int y = m; y; y &= y-1) bounds[m] = std::max(bounds[m], bounds[m ^ (y & -y)]);
    }
    return bounds;
}

struct Profile {
    int n, target, minimum = 1 << 28, maximum = -1;
    std::uint64_t count = 0, nodes = 0;
    Mask min_set = 0, max_set = 0, full;
    const std::vector<int>& known;
    std::ostream* sets;
    const std::array<int, 1 << block_size>& local;
    std::vector<std::vector<std::pair<Mask, Mask>>> endings;

    Profile(int length, const std::vector<int>& known_bounds,
            const std::array<int, 1 << block_size>& local_bounds, std::ostream* set_output)
        : n(length), target(known_bounds.at(n)), full(bit(n)-1), known(known_bounds),
          sets(set_output), local(local_bounds), endings(n) {
        for (int x=0; x<n; ++x)
            for (int d=1; 2*d<=x; ++d)
                endings[x].push_back({bit(x-d)|bit(x-2*d), x+d<n ? bit(x+d) : 0});
    }

    void record(Mask used, int triples) {
        ++count;
        if (sets) *sets << n << '\t' << triples << '\t' << positions(used) << '\n';
        if (triples < minimum) { minimum = triples; min_set = used; }
        if (triples > maximum) { maximum = triples; max_set = used; }
    }

    void search(int pos, int size, Mask used, Mask banned, int triples) {
        ++nodes;
        if (size == target) { record(used, triples); return; }
        while (pos<n && (banned & bit(pos))) ++pos;
        int need = target-size;
        if (known[n-pos] < need) return;
        Mask choices = full & ~banned & ~(bit(pos)-1);
        if (popcount(choices) < need) return;
        int upper = 0;
        Mask tail = choices >> pos;
        for (int lo=pos; lo<n; lo+=block_size) {
            upper += local[static_cast<unsigned>(tail) & ((1u << block_size)-1)];
            tail >>= block_size;
        }
        if (upper < need) return;
        int new_triples = 0;
        Mask new_banned = banned;
        for (const auto& [pair, future] : endings[pos]) {
            if ((used & pair) == pair) { ++new_triples; new_banned |= future; }
        }
        search(pos+1, size+1, used|bit(pos), new_banned, triples+new_triples);
        search(pos+1, size, used, banned, triples);
    }

    std::string positions(Mask set) const {
        std::ostringstream out;
        bool first = true;
        for (int i=0; i<n; ++i) if (set & bit(i)) {
            if (!first) out << ',';
            out << (i+1); first = false;
        }
        return out.str();
    }
};

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3)
        throw std::runtime_error("usage: extremizer_profiles last [sets.tsv]");
    int last = std::stoi(argv[1]);
    if (last<1 || last>=127) throw std::runtime_error("invalid interval");
    std::ofstream set_file;
    if (argc==3) {
        set_file.open(argv[2]);
        if (!set_file) throw std::runtime_error("cannot write set list");
    }
    std::vector<int> known(1,0);
    auto local=block_capacity();
    for (int size=1; size<=last; ++size) {
        auto start=std::chrono::steady_clock::now();
        // Deleting the endpoint leaves a set in the preceding interval.
        // Thus r4(size) is either r4(size-1) or r4(size-1)+1.
        known.push_back(known.back()+1);
        for (;;) {
            Profile p(size,known,local,argc==3 ? &set_file : nullptr);
            p.search(0,0,0,0,0);
            if (p.count==0) {
                if (known[size]==known[size-1]) throw std::logic_error("lost preceding witness");
                --known[size];
                continue;
            }
            auto elapsed=std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now()-start).count();
            std::cout<<size<<'\t'<<p.target<<'\t'<<p.count<<'\t'<<p.minimum<<'\t'<<p.maximum
                     <<'\t'<<p.positions(p.min_set)<<'\t'<<p.positions(p.max_set)
                     <<'\t'<<p.nodes<<'\t'<<elapsed<<std::endl;
            break;
        }
    }
}
