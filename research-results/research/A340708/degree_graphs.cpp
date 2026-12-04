// Independent exhaustive generator. Give a graph the lexicographically greatest
// row-major upper triangle among labelings with nonincreasing vertex degree.
// Swapping any equal-degree pair cannot improve that word. These necessary
// tests may emit multiple labelings of an isomorphism class, which is harmless.
#include <algorithm>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
constexpr int cap = 18;
int n, edges, degree[cap], need[cap], adjacency[cap];
long long emitted;

bool maximal_so_far(int done) {
    for (int p = 0; p < done; ++p) for (int q = p+1; q < n && degree[q] == degree[p]; ++q) {
        int earlier = ((1<<p)-1) & (adjacency[p]^adjacency[q]);
        if (earlier) {
            int first = earlier & -earlier;
            if (!(adjacency[p] & first)) return false;
            continue;
        }
        // The next affected bits are p's edges to k>p other than q.
        // An entry of row q for k>p is known if min(k,q) < done.
        int known = q < done ? (1<<n)-1 : (1<<done)-1;
        int later = known & ~((1<<(p+1))-1) & ~(1<<q) & (adjacency[p]^adjacency[q]);
        if (later && !(adjacency[p] & (later & -later))) return false;
    }
    return true;
}

void emit() {
    // Check connectivity because the spanning-tree consumer expects it.
    int reached=1, frontier=1;
    while (frontier) {
        int v=std::countr_zero(unsigned(frontier));
        frontier &= frontier-1;
        frontier |= adjacency[v] & ~reached;
        reached |= adjacency[v];
    }
    if (reached != (1<<n)-1) return;
    std::string out(1,char(63+n));
    int group=0,bits=0;
    for (int j=1;j<n;++j) for (int i=0;i<j;++i) {
        group=2*group+((adjacency[i]>>j)&1);
        if (++bits==6) { out.push_back(char(63+group)); group=bits=0; }
    }
    if (bits) out.push_back(char(63+(group<<(6-bits))));
    std::cout << out << '\n';
    ++emitted;
}

void rows(int i) {
    if (i==n) { emit(); return; }
    const int left=n-i-1;
    if (need[i]<0 || need[i]>left) return;
    int allowed=0, mandatory=0;
    int previous[cap];
    for (int j=i+1;j<n;++j) {
        if (need[j]>left) return;
        if (need[j]>0) allowed |= 1<<j;
        if (need[j]>left-1) mandatory |= 1<<j;
        previous[j]=-1;
        for (int k=j-1;k>i;--k)
            if (degree[k]==degree[j] && adjacency[k]==adjacency[j]) { previous[j]=k; break; }
    }
    int opt = allowed & ~mandatory;
    if (std::popcount(unsigned(mandatory))>need[i] || std::popcount(unsigned(allowed))<need[i]) return;
    for (int sub=opt;;sub=(sub-1)&opt) {
        int mask=sub|mandatory;
        if (std::popcount(unsigned(mask))==need[i]) {
            bool ordered=true;
            for (int j=i+1;j<n && ordered;++j) if ((mask & (1<<j)) && previous[j]>=0)
                ordered=(mask & (1<<previous[j]))!=0;
            if (ordered) {
                adjacency[i] |= mask;
                for (int bits=mask; bits; bits &= bits-1) {
                    int j=std::countr_zero(unsigned(bits));
                    adjacency[j] |= 1<<i; --need[j];
                }
                if (maximal_so_far(i+1)) rows(i+1);
                for (int bits=mask; bits; bits &= bits-1) {
                    int j=std::countr_zero(unsigned(bits));
                    adjacency[j] &= ~(1<<i); ++need[j];
                }
                adjacency[i] &= ~mask;
            }
        }
        if (!sub) break;
    }
}

void sequences(int i,int remaining,int upper) {
    if (i==n) {
        if (!remaining) { std::copy(degree,degree+n,need); rows(0); }
        return;
    }
    for (int d=std::min(upper,remaining-3*(n-i-1)); d>=3 && d*(n-i)>=remaining; --d) {
        degree[i]=d; sequences(i+1,remaining-d,d);
    }
}
}

int main(int argc,char** argv) {
    if (argc!=3) return 1;
    n=std::atoi(argv[1]); edges=std::atoi(argv[2]);
    if (n<4 || n>=cap || edges<0) return 2;
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    sequences(0,2*edges,n-1);
    std::cerr << n << " vertices, " << edges << " edges: " << emitted << " graph encodings\n";
}
