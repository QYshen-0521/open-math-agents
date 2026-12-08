# A273134 outside the residue 14 modulo 16

**Proposition.** If $n\ge1024$, $4\nmid n$, and $n\not\equiv14\pmod {16}$, then the number $a(n)$ in A273134 is at least two. The local Lean files prove the reductions and the constructive cases. The argument here invokes two published theorems for the final squarefree cases.

Write a diagonal solution as $(x,y,z,x)$. Its two linear forms are $8T$ and $6T$. With $T=2x+y+z$, their hypotenuse is $10T$. Such a solution needs only $y<z$ and $2x^2+y^2+z^2=n$.

## The numerical consequence of the class-number theorems

For a squarefree integer $m>1$ with $m\equiv1,2\pmod4$, let $r_3(m)$ count ordered triples of signed integers with squared norm $m$. All these triples are primitive. Gauss's formula gives $r_3(m)=12h(-4m)$. Here $-4m$ is the fundamental discriminant of the imaginary quadratic field $\mathbb{Q}(\sqrt{-m})$, so its order class number is its field class number. See [John Voight, *Quaternion Algebras*, Theorem 30.1.3, p. 530](https://jvoight.github.io/quat-book.pdf#page=550).

The largest absolute fundamental discriminants for imaginary quadratic class numbers $1,2,3,4$ are respectively $163,427,907,1555$. Thus $4m>1555$ implies $r_3(m)\ge60>48$. Each orbit under coordinate permutations and independent sign changes contains at most $3!2^3=48$ triples. At least two such orbits therefore exist. See [Mark Watkins, *Class numbers of imaginary quadratic fields*, Math. Comp. 73 (2004), 907–938, Table 4, p. 936](https://www.ams.org/mcom/2004-73-246/S0025-5718-03-01517-5/S0025-5718-03-01517-5.pdf#page=30) and [Dorian Goldfeld, *Gauss's Class Number Problem for Imaginary Quadratic Fields*, Table 1](https://www.math.columbia.edu/~goldfeld/GaussProblem.pdf).

## Squarefree odd indices

For squarefree odd $n\ge1024$, take $m=2n$. It is squarefree, $m\equiv2\pmod4$, and $4m=8n>1555$. In every representation of $2n$, exactly one coordinate is even, by reducing squares modulo four. Its absolute value is $2x$; sort the two odd positive absolute values as $u\le v$. Set $y=(v-u)/2$, $z=(v+u)/2$. Then $y<z$ and $2x^2+y^2+z^2=n$. The diagonal solution determines the three absolute values $2x,z-y,z+y$, and therefore determines its orbit. Two different orbits give two distinct A273134 solutions.

## Twice a prime

After the constructive reductions, the only even indices left in this branch have $n=2p$, where $p\ge512$ is prime and $p\equiv1\pmod4$. Apply the same count with $m=p$, so $4p>1555$. If a triple has three positive absolute values $r,s,t$, at least two differ because $p>3$ is prime. Choosing $r$ as the common diagonal coordinate gives
$$
 $r,|s-t|,s+t,r$.
$$
Its squared norm is $2p$, and $s,t>0$ ensure the strict middle inequality. Choosing a different coordinate value as the common diagonal yields a second solution.

Otherwise every orbit has a zero coordinate. The other two absolute coordinates $s,t$ are positive, because $p$ is not a square. They determine the diagonal solution $(0,|s-t|,s+t,0)$. Conversely $y,z$ recover the unordered positive pair as $(z-y)/2,(z+y)/2$. Two orbits again give two different solutions.

The verified reduction `oeis-a273134.R2`, its proved third hypothesis, and the verified child `oeis-a273134.R2.H2.R1` cover the remaining indices of the proposition. Consequently the original conjecture has only the unbounded residue $n\equiv14\pmod{16}$ left at the level of this mathematical argument. Its formal Lean proof still requires the cited Gauss counting formula and the small class-number bound, or a different proof of their numerical consequence. This proposition makes no inference about the exceptional residue.


The accompanying [Lean bridge](A273134-class-number-bridge.lean) defines $r_3$, proves the 48-element orbit bound, and derives the precise target `OMA.R_oeis_a273134_R2.H2` from the single numerical consequence of the two cited theorems. The bridge passed Lean 4.33.1 with standard axioms. Its external premise is explicit in `SunOrbit.class_number_bound_suffices`.
