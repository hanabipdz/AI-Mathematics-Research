# 葛立恒几何 Ramsey 问题的形式化状态

已通过 Lean 验证的结论为 14 ≤ Nstar ∧ Nstar < tower 3 36249。总定理为 GrahamR.combined_bounds。构造使用十三维避色实例和无条件上界证明。上界推出 Furukawa 2026 年的维数界。问题的精确值仍未确定。

完整源码和重放方法见 [README](README.md)。上界和下界分别使用有限计算，公理依赖通过 Audit.lean 与 AuditLower.lean 输出。计算采用 Lean 的 native_decide 信任机制。早期的 FinalConditional、PARALLEL-BOUND.md 和旧目录源码保留为历史检查点，当前结论以发布归档中的源码及审计为准。

## 补充核验

从发布归档提取源码，使用 mathlib 缓存独立重编下界所需的 15 个项目模块，全部成功。随后使用这些新编下界模块和已编上界模块重新核验总定理，公理依赖为 `propext`、`Classical.choice`、`Lean.ofReduceBool`、`Quot.sound`。上界的全部项目模块尚未在空构建目录中完成独立重编。
