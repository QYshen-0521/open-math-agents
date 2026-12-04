// Read nauty geng's graph6 stream. Count spanning trees exactly and check all
// terminals (for denominators) and all vertex splittings (for numerators).
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Edge = std::pair<int,int>;
using Graph = std::vector<Edge>;
using Int = long long;
constexpr int cap = 24;

Int minor(const Graph& edges, int n, int u, int v = -1) {
    int index[cap], k = 0;
    for (int i = 0; i < n; ++i) index[i] = i == u || i == v ? -1 : k++;
    Int a[cap][cap]{};
    for (auto [x,y] : edges) {
        int r = index[x], s = index[y];
        if (r >= 0) ++a[r][r];
        if (s >= 0) ++a[s][s];
        if (r >= 0 && s >= 0) { --a[r][s]; --a[s][r]; }
    }
    Int previous = 1;
    for (int i = 0; i + 1 < k; ++i) {
        Int pivot = a[i][i];
        if (!pivot) return 0;
        for (int r = i+1; r < k; ++r)
            for (int s = r; s < k; ++s)
                a[r][s] = (pivot*a[r][s] - a[i][r]*a[i][s]) / previous;
        previous = pivot;
    }
    return k ? a[k-1][k-1] : 1;
}

Graph decode(const std::string& word, int n) {
    Graph g;
    int bit = 0;
    for (int v = 1; v < n; ++v) for (int u = 0; u < v; ++u, ++bit)
        if ((word.at(1 + bit/6) - 63) & (1 << (5 - bit%6))) g.emplace_back(u,v);
    return g;
}

struct Record { Int value = 0; std::string word = "-"; int arg1 = -1, arg2 = -1; };
struct Summary { Int count = 0, high = 0; Record trees, den, num; };

void update(Record& r, Int x, const std::string& w, int a=-1, int b=-1) {
    if (x > r.value) r = {x,w,a,b};
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::array<Summary,28> summary{};
    // Independent literal witnesses from search.cpp and verify.py give these floors.
    const std::array<Int,9> floor{22233,39918,72049,126633,229870,409422,742947,1338961,2393755};
    std::string w;
    while (std::getline(std::cin,w)) {
        if (!w.empty() && w.back() == '\r') w.pop_back();
        if (w.empty()) continue;
        int n = w[0] - 63;
        if (n < 2 || n + 1 > cap || w.size() != 1u + (n*(n-1)/2 + 5)/6u)
            throw std::runtime_error("Expected a small graph6 record");
        Graph g = decode(w,n);
        int m = int(g.size());
        if (m >= int(summary.size())) throw std::runtime_error("Too many edges");
        auto& s = summary[m];
        ++s.count;
        Int tau = minor(g,n,n-1);
        if (!tau) throw std::runtime_error("Expected a connected graph");
        update(s.trees,tau,w);
        if (m < 19 || tau < floor[m-19]) continue;
        ++s.high;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
            Int f = minor(g,n,i,j);
            update(s.den,tau/std::gcd(tau,f),w,i,j);
        }
        // Identifying the two terminals in a potential numerator witness yields
        // g. Recover it by splitting an incident edge partition at one vertex.
        for (int i = 0; i < n; ++i) {
            std::vector<int> incident;
            for (int e = 0; e < m; ++e)
                if (g[e].first == i || g[e].second == i) incident.push_back(e);
            // Keep the last incident edge on the old vertex to avoid complements.
            for (int mask = 1; mask < (1 << (incident.size()-1)); ++mask) {
                Graph split = g;
                for (unsigned j = 0; j < incident.size(); ++j) if (mask & (1 << j)) {
                    auto& [u,v] = split[incident[j]];
                    if (u == i) u = n; else v = n;
                }
                Int trees = minor(split,n+1,n);
                if (trees) update(s.num,tau/std::gcd(tau,trees),w,i,mask);
            }
        }
    }
    for (int m = 0; m < int(summary.size()); ++m) {
        const auto& s = summary[m];
        if (!s.count) continue;
        std::cout << m << '\t' << s.count << '\t' << s.high;
        for (const Record* r : {&s.trees,&s.den,&s.num})
            std::cout << '\t' << r->value << '\t' << r->word << '\t' << r->arg1 << '\t' << r->arg2;
        std::cout << '\n';
    }
}
