import json
from pathlib import Path
import random
import numpy as np
from scipy import sparse
import sympy as sp
from update_eigenpairs import ExactShiftCache, cached_subspace, recycled_pairs

rng=random.Random(163537)
x=sp.Symbol('x')
tested=0
for n in range(2,7):
    for rep in range(3):
        raw=sp.Matrix(n,n,lambda i,j:rng.randint(-2,2))
        old=raw+raw.T
        cache=ExactShiftCache(old)
        for rank in [1,2]:
            u=sp.Matrix(n,rank,lambda i,j:rng.randint(-1,1))
            c=sp.diag(*(rng.choice([-3,-1,1,2]) for _ in range(rank)))
            v=c*u.T
            assert cache.updated_polynomial(u,v).all_coeffs()==(old+u*v).charpoly(x).all_coeffs()
            tested+=1
assert ExactShiftCache(sp.Matrix([[0,1],[1,0]])).rows[0][-1]
worst=0
for n in [12,25,60]:
    rest=sparse.diags([-np.ones(n-1),np.arange(n)*0.13+2,-np.ones(n-1)],[-1,0,1],format='csr')
    q,aq=cached_subspace(rest,k=3)
    edit=sparse.csr_matrix(([13.,.7,.7],([0,2,5],[0,5,2])),shape=(n,n))
    vals,vec,residuals=recycled_pairs(rest,edit,q,aq)
    expected=np.linalg.eigvalsh((rest+edit).toarray())[-2:][::-1]
    assert np.allclose(vals,expected,rtol=0,atol=1e-8)
    worst=max(worst,float(np.max(residuals)))
assert worst<1e-7
result={"exact_updates_compared_to_full_characteristic_polynomial":tested,
        "sparse_numerical_test_dimensions":[12,25,60],"maximum_updated_pair_residual":worst}
Path(__file__).with_name('implementation-check.json').write_text(json.dumps(result,indent=2),encoding='utf8')
print(result)
