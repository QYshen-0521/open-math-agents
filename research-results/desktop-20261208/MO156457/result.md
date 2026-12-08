# Decidability of the integer constraints in MO 156457

The constraints in the question admit a decision algorithm. With n rows, construct at most 3^n ordinary quadratic equations, each in 4n+1 nonnegative integer variables. Test each for solubility using the Grunewald–Segal decision theorem. The construction works for signed input coefficients and for zero rows. [Original question](https://mathoverflow.net/questions/156457) · [Grunewald and Segal, 2004](https://doi.org/10.1515/crll.2004.023)

For a row with 0 ≤ a and 0 ≤ r ≤ al, choose one of the following parametrizations. All parameters in the table range independently over the nonnegative integers.

| Case | a | r | l |
| --- | --- | --- | --- |
| Zero | 0 | 0 | u−v |
| Positive, r=al | 1+u | (1+u)v | v |
| Positive, r<al | 1+u+v | (1+u+v)w+u | 1+w+t |

For the strict case divide r by a. Set w to its quotient and u to its remainder. Then v=a−1−u is nonnegative, as is t=l−1−w. Conversely, substitution in each row proves the required inequalities. In the zero case l is allowed to have either sign.

Replace k by the sum of the a values plus a new nonnegative slack variable. Each a and l is affine, and each r is quadratic. Consequently the surviving equality, including each product of an a and an affine expression in the l values, has total degree at most two. Testing a branch over nonnegative integers is equivalent to testing it over positive integers by shifting each variable by one.

The Lean reduction proves the computable map into the finite family, gives the explicit polynomial for each branch, bounds its total degree, and proves equivalence of roots in both directions. Its companion proves the three parametrizations in full. Completing the site's root in Lean requires a formal theorem deciding the resulting quadratic equations. The mathematical decision procedure uses the published theorem for that step.

The accompanying Python code expands the coefficients without constructing a decision procedure for a general quadratic equation. Its tests check 8,392 feasible rows and compare 1,092 ordinary polynomials with the original equality, including empty rows, truncated coefficient lists and negative coefficients.
