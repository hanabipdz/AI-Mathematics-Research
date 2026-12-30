# 葛立恒共面同色四点问题的坐标归约

本分支保存 Furukawa 方法的 Lean 4.19.0 条件归约。三个源文件已使用 mathlib v4.19.0 编译。定理的公理审计仅包含 `propext`、`Classical.choice`、`Quot.sound`。

- `GrahamFurukawa.placed_shift` 证明省略指定位置后的两种坐标放置在同步翻转时相等。
- `GrahamFurukawa.parallel_colour` 证明各副本的着色一致时，同向平行边在基准副本上同色。
- `GrahamFurukawa.placed_rect` 证明坐标放置保持矩形。
- `GrahamFurukawa.pairIndex_64_card` 证明 64 个顶点的无序边共有 2016 条。
- `GrahamFurukawa.forces_of_ramseyEdges` 从六维平行边引理和 12 元 Ramsey 性质推出原题在给定维数成立。
- `GrahamFurukawa.nstar_le_of_ramseyEdges` 给出对应的条件上界。

**尚未完成** `ParallelSeed` 的证明、`Ramsey12Edges` 的显式上界及数值比较。条件定理尚未证明 `Nstar < 2↑↑16`。最初的 `Ramsey12` 使用有序顶点对和对角线，`Ramsey12Edges` 则采用 2016 条无向边作为颜色编码。

## 复验

在原 GrahamLean 项目根目录将三个文件复制到 `Graham/`。使用 Lean 4.19.0 和 mathlib v4.19.0：

    lake build Graham.Basic
    lake build Graham.FurukawaShift
    lake build Graham.FurukawaLift
    lake env lean Graham/FurukawaEdges.lean

## 参考

Koki Furukawa, *On the geometric Ramsey problem of Graham and Rothschild*, arXiv:2612.14694，2026 年 12 月 8 日首次提交，见 https://arxiv.org/abs/2612.14694 。论文报告的上界为 2↑↑16，结论依赖 Lavrov、Lee、Mackey 的六维平行边引理。

本分支保留独立的条件归约，原有上界检查点尚未替换。
