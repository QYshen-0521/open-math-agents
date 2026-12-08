"""Compare sparse power reconstruction with direct characteristic polynomials."""
import random
import sympy as s
import spectral_gap as alg


def rows(matrix):
    return alg.sparse_rows({"n":len(matrix),"entries":[(i,j,v) for i,row in enumerate(matrix)
                                                       for j,v in enumerate(row) if v]})


def main():
    rng=random.Random(158669)
    tested=0
    for n in range(1,7):
        for _ in range(6):
            mat = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1):
                    mat[i][j]=mat[j][i]=rng.choice([0,0,-2,-1,1,2,3])
            poly=alg.characteristic_from_traces(rows(mat))
            assert poly.all_coeffs()==s.Matrix(mat).charpoly().all_coeffs()
            roots=poly.real_roots(radicals=False)
            eig=[x.evalf(60) for x in roots if x>0]
            for shift in [s.Rational(0),s.Rational(1,2)]:
                sign_count=tuple(sum(1 for z in roots if bool(t(z))) for t in
                                 [lambda x:x<shift,lambda x:x==shift,lambda x:x>shift])
                assert alg.inertia(rows(mat),shift)==sign_count
            sliced=alg.slice_positive(rows(mat),min(3,n),s.Rational(1,100))
            for (lo,hi),x in zip(sliced['eigenvalue_intervals'],eig):
                assert s.Rational(lo)<=x<=s.Rational(hi)
            for cap in [0,1,3,10]:
                result=alg.largest_exact_gap(poly,cap)
                gaps=[b-a for a,b in zip(eig[:cap],eig[1:cap])]
                i=result['index']
                if not gaps: assert i is None
                else: assert abs(gaps[i-1]-max(gaps))<s.Rational(1,10**45)
                tested+=1
    R=s.Rational
    x=s.Symbol('x')
    # Equal irrational neighboring gaps, from two rational Jacobi blocks and the rational center.
    p=s.Poly((x-3)*((x-3)**2-2)*((x-3)**2-8),x)
    assert alg.largest_exact_gap(p,5)['index']==1
    assert alg.inertia(rows([[0,2,1],[2,0,3],[1,3,0]]),s.S.Zero)==(2,0,1)
    tiny=R(1,10**24)
    p=s.Poly((x-1)*(x-2)*(x-3-tiny),x)
    assert alg.largest_exact_gap(p,3)['index']==2
    A=alg.sparse_rows({'n':6,'entries':[(1,1,2),(2,2,6),(3,3,6),(4,4,11),(5,5,19)]})
    assert alg.largest_exact_gap(alg.characteristic_from_traces(A),4)['index']==3
    sliced=alg.slice_positive(A,4,s.Rational(1,100))
    assert sliced['unique_maximizer_certified'] and sliced['index']==3 and sliced['nullity']==1
    numeric=alg.numerical_psd(A,4,1,1e-10)
    assert numeric['index']==3 and abs(numeric['gap']-5)<1e-9
    assert max(numeric['residual_norms'])<1e-9
    bad_inputs=[{'n':2,'entries':[(0,1,1)]},{'n':1,'entries':[(-1,0,2)]}]
    for bad in bad_inputs:
        try: alg.sparse_rows(bad)
        except ValueError:pass
        else:raise AssertionError(bad)
    print(f'{tested} random matrix/cap combinations passed; exact ties, 10^-24 separation, sparse PSD, and invalid inputs passed.')


if __name__=='__main__':
    main()
