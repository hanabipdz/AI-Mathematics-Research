# 葛立恒共面同色四点问题

本目录给出 Furukawa 方法的坐标归约和六维平行边引理的完整 Lean 证明。使用 Lean 4.19.0、mathlib v4.19.0 本地编译通过。

- `FurukawaShift`、`FurukawaLift` 证明坐标平移、平行边同色和矩形保持。
- `FurukawaEdges` 将 12 元 Ramsey 性质的颜色编码精确化为 2016 个无序边。
- `FurukawaDirection`、`FurukawaDirections` 证明平行边与带符号方向两种表述等价。
- `FurukawaNormalize` 证明坐标置换与颜色互换允许归一化。
- `FurukawaSeedData`、`FurukawaSeedCheck` 检查 1771 个方向约束对应的矩形。
- `FurukawaSeedCNF`、`FurukawaCertificate` 使用经 Lean LRAT 检查器核验的证书证明 `ParallelSeed`。

**当前范围** 六维引理已证明。此路线尚未在 Lean 中完成 12 元超图 Ramsey 的显式数值界，因此 `forces_of_ramseyEdges` 仍带 Ramsey 性质假设。原检查点的另一条上界路线保存在 `graham/lean-checkpoint`。

## 复验

先按 `graham/lean-checkpoint/restore.py` 恢复 GrahamLean 项目，再运行

```sh
python3 graham/lean-furukawa/restore-seed.py graham/lean-checkpoint/restored/GrahamLean
cd graham/lean-checkpoint/restored/GrahamLean
lake update
lake exe cache get
lake build Graham.FurukawaCertificate
lake env lean Graham/FurukawaCertificate.lean
```

`restore-seed.py` 校验压缩包和解压后 LRAT 证书的 SHA-256。六维引理的公理审计为 `propext`、`Classical.choice`、`Lean.ofReduceBool`、`Quot.sound`。其中 `Lean.ofReduceBool` 来自 `native_decide`。

## 参考

Koki Furukawa, *On the geometric Ramsey problem of Graham and Rothschild*, arXiv:2612.14694，2026 年 12 月 8 日首次提交。论文报告的上界为 2↑↑16。六维平行边引理出自 Lavrov、Lee、Mackey。
