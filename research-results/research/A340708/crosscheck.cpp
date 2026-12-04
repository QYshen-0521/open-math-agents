// Independent arithmetic for the 19- and 20-edge enumeration. The determinant
// is computed by full Gaussian elimination in a prime field; the spanning-tree
// count is <= 2^20, so its residue mod 998244353 recovers the integer exactly.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>

constexpr long long prime = 998244353;
long long inverse(long long x) {
    long long result = 1;
    for (long long e = prime-2; e; e >>= 1) {
        if (e & 1) result = result*x % prime;
        x = x*x % prime;
    }
    return result;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string w;
    std::array<long long,21> maximum{}, count{};
    while (std::getline(std::cin,w)) {
        if (!w.empty() && w.back() == '\r') w.pop_back();
        if (w.empty()) continue;
        int n = w[0] - 63, next = 1, bits = 0, current = 0, m = 0;
        if (n < 2 || n > 14) throw std::runtime_error("Unexpected graph order");
        long long a[14][14]{};
        for (int y=1; y<n; ++y) for (int x=0; x<y; ++x) {
            if (bits == 0) { current = w.at(next++) - 63; bits = 6; }
            if (current & (1 << --bits)) {
                ++m; ++a[x][x]; ++a[y][y];
                a[x][y] = a[y][x] = prime-1;
            }
        }
        if (m > 20) throw std::runtime_error("Too many edges");
        long long det = 1;
        // Ground vertex zero, rather than the last vertex.
        for (int k=1; k<n; ++k) {
            if (a[k][k] == 0) throw std::runtime_error("Unexpected zero pivot");
            det = det*a[k][k] % prime;
            long long reciprocal = inverse(a[k][k]);
            for (int i=k+1; i<n; ++i) if (a[i][k]) {
                long long c = (prime-a[i][k])*reciprocal % prime;
                for (int j=k+1; j<n; ++j) a[i][j] = (a[i][j] + c*a[k][j]) % prime;
            }
        }
        ++count[m]; maximum[m] = std::max(maximum[m],det);
        if ((m==19 && det>=22233) || (m==20 && det>=39918))
            std::cout << "H " << m << ' ' << det << ' ' << w << '\n';
    }
    for (int i=0; i<=20; ++i) if (count[i])
        std::cout << "M " << i << ' ' << maximum[i] << ' ' << count[i] << '\n';
}
