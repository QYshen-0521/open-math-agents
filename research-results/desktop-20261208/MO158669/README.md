# 稀疏对称矩阵最小正特征值之间的最大间隔

给定实对称矩阵，将正特征值按重数从小到大排列。在前 `cap` 个中，求最大的相邻差及其左端位置。输出索引从 1 开始。少于两个正特征值时，输出空索引。原作者还希望能处理零特征值和大型稀疏输入。[原问题](https://mathoverflow.net/questions/158669)

在本目录运行下列命令。示例有一个零特征值，前四个正特征值是 2、6、6、11，答案为第 3 个间隔，长度 5。

```powershell
uv run --isolated --with sympy -- python spectral_gap.py example.json --cap 4
uv run --isolated --with sympy -- python spectral_gap.py example.json --cap 4 --method slice --radius 1/100
uv run --isolated --with sympy --with scipy -- python spectral_gap.py example.json --cap 4 --method numerical-psd --nullity 1
```

输入采用 JSON，`n` 是维数，`entries` 中每项是从 0 开始的行号、列号和有理权重。分数用字符串，例如 `"2/7"`。非对角项的两个方向都要给出，同位置的多项会相加。矩阵以每行一个字典保存，省略零元素。

| 模式 | 场景 | 保证和代价 |
|---|---|---|
| `exact` | 中小型有理矩阵，要求精确答案 | 对各基向量反复做稀疏矩阵向量乘法，累加幂迹，用 Newton 恒等式还原特征多项式。精确隔离实根，计入重数，并列取最左。计算次数为维数的平方次矩阵向量乘法，代数数比较可能很慢。|
| `slice` | 允许不定、奇异，关心少量低端正特征值，要求可检验的误差 | 对若干移位作有理对称消元，通过惯性计数，二分包住指定次序的特征值。逐个给出严格包围区间和仍可能最大的间隔。若候选唯一便证明其为真正的唯一最大间隔，存在歧义时可缩小 `--radius`。稀疏消元可能产生填充，有理数的分子分母也可能增长。 |
| `numerical-psd` | 已知半正定、已知准确零度，需要数值估计 | 以 CSR 储存输入，通过 SciPy `eigsh(which="SA")` 计算最小代数特征对。要求零度加所取个数小于维数。输出残差便于检查收敛。重根、极小谱隙等情形下，仅凭残差不足以证明取全目标特征值。 |

在 `slice` 中，对 $A-tI$ 的负、零、正惯性数分别统计小于、等于、大于 $t$ 的特征值。消元采用非零对角元的一阶主元。若整个剩余块对角为零，又有非零非对角元 $a$，主元 `[[0,a],[a,0]]` 可逆且正负惯性各一。可逆合同变换将主元块与 Schur 补分离，逐次相加得到准确计数。以行绝对和给出初始谱上界。所有计算均为有理运算，特征值区间中点的误差至多为 $r$。一个间隔的误差至多为 $2r$，所选间隔与真正最大值相差至多 $4r$。若最终候选仍有多个，该模式会保留全部可能的最大位置。

对超大浮点稀疏系统，SLEPc 支持 Hermitian 问题的区间谱切片与并行处理。采用公开软件的惯性计数和变换配置时，需要能够进行稀疏分解的线性求解后端。区间端点宜避开特征值。对本题还应确认零与左端点之间的正特征值数目。实际规模取决于分解填充、可用内存和所选区间中的谱密度。[SLEPc EPS 文档](https://slepc.upv.es/release/documentation/manual/eps.html) [SciPy eigsh 文档](https://docs.scipy.org/doc/scipy/reference/generated/scipy.sparse.linalg.eigsh.html)

Lean 两份原件证明了通用实对称矩阵的稀疏幂迹重建、任意正谱前缀的间隔索引和 $4r$ 误差界。Python 中的有理消元是配套算法。可用下列命令交叉检查稀疏幂迹与直接特征多项式、不同移位下的惯性和根的包围区间，案例还包括无理数间隔完全相等、相差 $10^{-24}$ 的有理间隔、重复零和无效输入。

```powershell
uv run --isolated --with scipy --with sympy -- python check_cli.py
```
