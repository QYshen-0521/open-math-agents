"""Recycled sparse Ritz calculations and exact finite-rank secular interpolation."""
import numpy as np
from scipy import linalg, sparse
from scipy.sparse.linalg import eigsh, lobpcg


def cached_subspace(a, k=2):
    """Return retained orthonormal vectors Q and the cached A@Q."""
    _,q=eigsh(a,k=k,which="LA")
    return q,a@q


def recycled_pairs(a, edit, q, aq, tol=1e-9, seed=163537):
    """Compute two largest algebraic Ritz values after a symmetric sparse edit."""
    n=a.shape[0]
    if n<2 or a.shape!=(n,n) or edit.shape!=a.shape:
        raise ValueError("expected equally sized symmetric square matrices, n >= 2")
    if (a-a.T).nnz or (edit-edit.T).nnz:
        raise ValueError("both input matrices must be symmetric")
    if q.shape!=aq.shape or q.shape[0]!=n or q.shape[1]<2:
        raise ValueError("retain at least two columns of Q and the matching product A@Q")
    if not np.allclose(q.T@q,np.eye(q.shape[1]),rtol=0,atol=1e-9):
        raise ValueError("Q must have orthonormal columns")
    b=(a+edit).tocsr()
    bq=aq+edit@q
    projected=q.T@bq
    residual=bq-q@projected
    # A direction outside the retained space can become dominant with zero retained residual.
    # Include the changed coordinate directions and a small independent random exploratory block.
    support=np.unique(edit.nonzero()[0])
    coordinates=np.zeros((n,support.size))
    coordinates[support,np.arange(support.size)]=1
    random=np.random.default_rng(seed).normal(size=(n,min(2,n)))
    basis=linalg.orth(np.column_stack((q,residual,coordinates,random)))
    small=basis.T@(b@basis)
    vals,vec=linalg.eigh(small,subset_by_index=(small.shape[0]-2,small.shape[0]-1))
    x=basis@vec
    if basis.shape[1]<n:
        # The block method evaluates the new operator after every iteration.
        vals,x=lobpcg(b,x,largest=True,tol=tol,maxiter=300)
    order=np.argsort(vals)[::-1]
    vals,x=vals[order],x[:,order]
    return vals,x,np.linalg.norm(b@x-x*vals,axis=0)


class ExactShiftCache:
    """Use exact old shifted LU factors to recover a small rational update globally."""
    def __init__(self,a):
        import sympy as sp
        if not a.is_square or a!=a.T:
            raise ValueError("expected a symmetric matrix")
        self.n=a.rows
        self.rows=[]
        t=0
        while len(self.rows)<self.n+1:
            block=t*sp.eye(self.n)-a
            lower,upper,swaps=block.LUdecomposition()
            det=(-1)**len(swaps)*sp.prod(upper.diagonal())
            if det:self.rows.append((sp.Integer(t),det,lower,upper,swaps))
            t+=1

    def updated_polynomial(self,u,v):
        import sympy as sp
        if u.rows!=self.n or v.rows!=u.cols or v.cols!=self.n or u*v!=(u*v).T:
            raise ValueError("expected a symmetric update U V")
        samples=[]
        for t,det,lower,upper,swaps in self.rows:
            rhs=u.permuteFwd(swaps)
            w=upper.upper_triangular_solve(lower.lower_triangular_solve(rhs))
            samples.append((t,det*(sp.eye(u.cols)-v*w).det()))
        x=sp.Symbol('x')
        return sp.Poly(sp.interpolate(samples,x),x,domain=sp.QQ)


if __name__=="__main__":
    import sympy as sp
    # The old top two have zero updated residual although a formerly lower eigenvalue passes both.
    a=sparse.diags([7.,6.,3.,2.,1.,0.,-1.,-2.,-3.,-4.,-5.,-6.],format='csr')
    q=np.eye(12)[:,:2]
    e=sparse.csr_matrix(([9.],([3],[3])),shape=a.shape)
    vals,x,err=recycled_pairs(a,e,q,a@q)
    assert np.allclose(vals,[11,7]) and np.max(err)<1e-8
    old=sp.diag(7,6,2)
    cache=ExactShiftCache(old)
    u=sp.Matrix([0,0,1])
    p=cache.updated_polynomial(u,sp.Matrix([[0,0,9]]))
    assert list(reversed(p.real_roots()))[:2]==[11,7]
    print("old retained residuals are both zero; recomputed top two =",vals,"residual norms =",err)
    print("exact updated characteristic polynomial =",p.as_expr())
