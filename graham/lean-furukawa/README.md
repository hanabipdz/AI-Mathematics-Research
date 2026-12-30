# 葛立恒共面同色四点问题的坐标归约

本分支保存 Furukawa 方法的 Lean 4.19.0 条件归约。两个源文件已使用 mathlib v4.19.0 编译。下列定理的公理审计仅包含 `propext`、`Classical.choice`、`Quot.sound`。

- `GrahamFurukawa.placed_shift` 证明省略指定位置后的两种坐标放置在同步翻转时相等。
- `GrahamFurukawa.parallel_colour` 证明各副本的着色一致时，同向平行边在基准副本上同色。
- `GrahamFurukawa.placed_rect` 证明坐标放置保持矩形。
- `GrahamFurukawa.forces_of_ramsey` 从有限平行边引理和 12 元 Ramsey 性质推出原题在给定维数成立。

**尚未完成** `ParallelSeed` 的证明、`Ramsey12` 的显式上界与数值比较。最后一个定理带有这两项假设，尚未证明 `Nstar < 2↑↑16`。这里的颜色类型包含有序顶点对和对角线，颜色数估计需与论文采用的 2016 条无向边编码对齐，或单独核实较粗估计。

## 复验

在原 GrahamLean 项目根目录将这两个文件复制到 `Graham/`，使用 Lean 4.19.0 和 mathlib v4.19.0：

    lake build Graham.Geometry
    lake build Graham.FurukawaShift
    lake env lean Graham/FurukawaLift.lean

## 参考

Koki Furukawa, *On the geometric Ramsey problem of Graham and Rothschild*, arXiv:2612.14694，2026 年 12 月 8 日首次提交，见 https://arxiv.org/abs/2612.14694 。论文报告的上界为 2↑↑16，结论依赖 Lavrov、Lee、Mackey 的六维平行边引理。

本分支保留独立的条件归约，不替换原有完整上界项目。
