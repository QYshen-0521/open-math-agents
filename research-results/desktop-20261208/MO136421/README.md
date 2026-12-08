# MO-136421 稀疏矩阵最大和子矩形

给定对角矩阵 D 和置换矩阵 P，可以在 O(n²) 次标量运算中找到 DP 的最大和子矩形。输入为按列排列的 n 个置换位置及其权重。原作者希望找到胜过 O(n² log n) 的方法。Barbay、Chan、Navarro 与 Pérez-Lantero 已在 2013 年给出平面加权点集的二次时间算法。本目录提供针对置换支撑的端点分治算法、Lean 证明和可返回坐标的 Python 实现。[原题](https://mathoverflow.net/questions/136421) · [原论文，第 2 节](https://users.dcc.uchile.cl/~gnavarro/ps/cccg13.pdf)

## 数学与运行时间

从列 j 读出处于第 r 行的权重 w。给定行区间 [a,b] 时，把区间外的列权重置零，矩形搜索就变成一维最大连续区间和。每段保存四个数，分别是总和、最大前缀和、最大后缀和及最大子段和。两段合并只需常数次加法和比较。

让 a、b 各在宽度 h 的整数区间里变化。如果某一列的行号对整组端点都被选中或都被排除，就固定它的值，并把相邻固定段合并。继续变化的行号位于两个宽度为 h 的区间之并。每一行最多出现一次，因此至多有 2h 个活动点及 2h+1 个固定段。两组端点同时二分，产生四个宽度减半的子问题。最多 4h+1 个词元的压缩序列维持这个界，四叉树的加权节点总数满足 W(1)=1、W(2h)=4W(h)+2h，解为 W(h)=2h²−h。令 N 为不小于 n 的最小二次幂，Lean 证明实际递归扫描计数至多 24W(N)。这是固定成本加法和比较的模型。

Lean 主定理同时证明最大值能够达到，且比任何候选都大或相等。程序按列扫描一次，取回达到该权重的列端点。非空约束在 n≥2 且最佳分数为零时可取一个置换支撑以外的单格。n=1 直接返回唯一的单元格。

## 本地运行

在本目录运行 `python max_rectangle.py` 会验证 403 个实例。测试覆盖了 n≤3 的全部置换和来自 {−1,0,1} 的全部权重，另有 n=4 到 14 的 220 个定种子随机实例。每次都逐项验证最优值和返回坐标。对整数或 Python 的 Fraction 权重，运算精确。

```python
from max_rectangle import maximum_rectangle

score, row_low, row_high, col_low, col_high = maximum_rectangle(
    rows=[2, 0, 3, 1],
    weights=[7, -10, 6, 4],
)
```

两个 Lean 文件经网站 lint、Lean 4.33.1 类型核验和独立 LeanChecker 重放。结果在 verification.json 与 kernel-replay.json。网站实际收录状态由上游审核决定。
