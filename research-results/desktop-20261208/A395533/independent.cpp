// Exhaustive cross-check for A395533 using the balanced-factor criterion.
// Each worker sieves an interval with halos on both ends. The bit formula
// detects exact runs (both neighbours absent) without skipping candidates.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

using U = std::uint64_t;
constexpr U block_size = 1ULL << 23;
constexpr U missing = std::numeric_limits<U>::max();
using Hits = std::array<U, 2>;

Hits run(U lo, U hi) {
    U begin = lo >= 64 ? lo - 64 : 0;
    U end = hi + 64;
    std::vector<U> words((end-begin+63)/64+1, 0);
    for (U a = 1; a*a < end; ++a) {
        U b0 = std::max(a, (begin+a-1)/a);
        U b1 = std::min(2*a, (end-1)/a);
        if (b0 > b1) continue;
        for (U k = a*b0-begin; k <= a*b1-begin; k += a)
            words[k/64] |= U{1} << (k%64);
    }
    Hits out{missing, missing};
    for (U off = lo; off < hi; off += 64) {
        U w = (off-begin)/64, v = words[w];
        U preceding = v << 1 | (w ? words[w-1] >> 63 : 0);
        U start = v & ~preceding;
        if (!start) continue;
        auto ahead = [&](int d){ return (v>>d) | (words[w+1]<<(64-d)); };
        for (int j=1; j<13 && start; ++j) start &= ahead(j);
        for (int len=13;len<=14 && start;++len) {
            U next = ahead(len), exact = start & ~next;
            if (exact) {
                U hit=off+std::countr_zero(exact);
                if (hit<hi) out[len-13]=std::min(out[len-13],hit);
            }
            start &= next;
        }
    }
    return out;
}
int main(int argc,char**argv) {
    U cap = argc>1 ? std::strtoull(argv[1],nullptr,10) : 6500000000ULL;
    Hits first{missing,missing};
    for(U base=0;base<cap;base+=block_size*16) {
        std::array<Hits,16> results;
        #pragma omp parallel for num_threads(2)
        for(int j=0;j<16;++j) {
            U lo=base+block_size*j;
            results[j]=lo<cap ? run(lo,std::min(cap,lo+block_size)) : Hits{missing,missing};
        }
        for(auto h:results) for(int j=0;j<2;++j) first[j]=std::min(first[j],h[j]);
        std::cout<<std::min(cap,base+block_size*16)<<" "<<first[0]<<" "<<first[1]<<std::endl;
        if(first[0]!=missing && first[1]!=missing) break;
    }
}
