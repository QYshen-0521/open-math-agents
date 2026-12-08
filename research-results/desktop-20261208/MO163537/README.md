# 稀疏矩阵改变少数元素后怎样继续 Lanczos 迭代

Hubert 要计算大型实对称矩阵最大的两个特征值。他已保存旧迭代结果，改变少数元素后却仍收敛到原矩阵的数值。可以保留已有正交向量，但须重新计算它们代表的新矩阵作用。[MathOverflow 原题](https://mathoverflow.net/questions/163537/lanczos-algorithm-with-thick-restart-on-a-dynamic-matrix)

设改动为 $E=UV$，新矩阵为 $B=A+E$，旧子空间正交基为 $Q$。用 $D=U(VQ)$ 更新缓存 $BQ=AQ+D$。旧投影矩阵 $T=Q^TAQ$ 的更新为 $T'=T+Q^TD$。旧残差 $R=AQ-QT$ 的更新为 $R'=R+D-Q(Q^TD)$。重新对角化小矩阵 $T'$ 后，每个 Ritz 向量的完整新残差恰好是 $R'c$，其中 $c$ 是它在旧基中的坐标。由此可以给下一轮提供正确的方向，同时复用旧 $AQ$。

即便新残差为零，也可能遗漏一个从旧子空间外跃升至最大值的方向。例如对角元 7、6、2 中把 2 加到 11，旧向量仍给出精确的 7 和 6，而最大的两个已成为 11 和 7。配套稀疏程序把改动涉及的坐标方向与少数探索向量加入保留空间，再对更新后的矩阵做块迭代。这是数值方法。迭代后报告真实新残差，未假设每一组输入都能无条件确定谱序号。

Lean 还验证了一条可保证全局正确的路线。对于 $n+1$ 个旧谱之外的不同实数 $t$，从旧分解取得 $d_t=\det(tI-A)$ 与薄线性系统的解 $W_t=(tI-A)^{-1}U$。新特征多项式在该点等于 $d_t\det(I-VW_t)$。新行列式的阶数是矩阵 $U$ 的列数。Lagrange 插值重建全部特征多项式，包括没有移动和有重数的特征值，按降序取两个即可。Lean 证明所需节点总能选到。精确程序使用有理数和可重复用于多次编辑的旧移位 LU 分解；所需分解数、算术精度和内存使它适合小规模验证。

在本目录可以运行以下命令。第一条演示上面的谱序变化，第二条把低秩更新与直接重新计算的特征多项式、稠密数值特征值作比较。

```powershell
uv run --isolated --with scipy --with sympy -- python update_eigenpairs.py
uv run --isolated --with scipy --with sympy -- python check_update.py
```
