# 葛立恒几何 Ramsey 问题的平行边证明

本目录形式化二维平面四点的六条边同色问题。记 `Nstar` 为使任意二色边染色均含同色共面四点的最小维数。Lean 已证明以下上界

```text
Nstar ≤ twr_5(2112) < twr_9(1) = 2 ↑↑ 9
twr_0(x) = x
twr_(k+1)(x) = 2 ^ twr_k(x)
```

## 证明结构

1. `ParallelSelection` 从任意对称染色中选出保平衡关系的六维立方体，使平行的有向差型边同色。
2. `ParallelNormalize` 通过置换坐标与交换颜色，将三条同色单位方向归一化。
3. `ParallelFinite` 与 `ParallelSemantic` 将方向编码和实际矩形对应。有限公式包含 1771 对矩形约束及三个单位约束。
4. `ParallelCertified` 使用 Lean 的 LRAT 检查器验证不可满足性。压缩轨迹位于 `ParallelTrace`，解码器将 DIMACS 变量映射到 Lean 检查器所用的变量编号。
5. `ParallelForces` 将有限引理搬回原始立方体，`ParallelTower` 验证数值估计，`ParallelUpperBound` 给出最终定理及公理审计。
6. `nstar_lt_tetration9` 给出便于比较的严格上界 `Nstar < 2 ↑↑ 9`。

本路线使用 Lavrov、Lee、Mackey 的六维平行边引理，参见 [原论文](https://arxiv.org/abs/1304.6910)。Furukawa 的 [2026 年论文](https://arxiv.org/abs/2612.14694) 给出了另一种归约与上界。本项目的贡献是这里的稳定块选择、显式估计及可重放的有限证书。尚未证明此前条件路线的三层塔候选 `tower 3 16003`，详见 `GrahamR/FinalConditional.lean`。

## 编译

使用 Lean 4.19.0 和 mathlib v4.19.0。

```sh
lake update
lake exe cache get
python3 scripts/build_parallel.py
```

该脚本只编译最终定理的本地依赖。轨迹约 57 MB，完整核验需要较多时间和内存。强制重编译可加 `--rebuild`。最终文件打印定理的公理依赖。有限计算使用 `native_decide`。本次审计得到 `propext`、`Classical.choice`、`Lean.ofReduceBool`、`Quot.sound`，未发现 `sorryAx`。

## 证书生成

`data/parallel-q6.cnf` 是经归一化的 SAT 输入。运行 `python3 scripts/parallel/generate_q6.py /tmp/q6` 可重新生成方向表、矩形见证和 CNF。`trim_lrat.cpp` 用于裁剪和重新编号仅含 RUP 的 LRAT 轨迹。`pack_trace.py` 将裁剪结果编码成 Lean 文件。求解器和这些脚本不在证明信任边界内，Lean 会重新核验生成数据。

`RectangleSelection` 是进一步研究用的稳定矩形选择引理，尚未给出三层塔的无条件证明。
