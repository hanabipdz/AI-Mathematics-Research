# Graham 上界 R156

在 R155 的完整证明基础上增加自然数上界 `Nstar < tower 3 34952`，并证明它严格小于 `tower 16 1`。后者等于 2↑↑16。比较引理独立于巨大计算，使用递归和单调性证明。

完整项目由 restore.py 恢复。运行 `lake build Graham` 和 `lake env lean Graham/MainAudit.lean` 检查。上界证明依赖 Lean 的 native_decide，公理审计会显示 Lean.ofReduceBool。
