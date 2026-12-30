# Graham 共面同色四点问题的 Lean 上界

默认入口恢复后导入 Graham.FinalR156。主要定理如下。

```lean
Graham.nstar_integer_bound : Graham.Nstar < Graham.tower 3 34952
Graham.nstar_published_bound : Graham.Nstar < Graham.tower 16 1
Graham.nstar_real_tower_bound : (Graham.Nstar : ℝ) < Graham.realTower 4 (151/10)
```

tower 0 x = x，tower (k+1) x = 2 ^ tower k x。第二个定理将第一个上界与 Furukawa 的 2↑↑16 比较。Nstar 是存在同色共面四点完全图所需的最小维数。

在检查点目录运行

```sh
python3 restore.py
cd restored/GrahamLean
lake update
lake exe cache get
lake build Graham
lake env lean Graham/MainAudit.lean
```

项目固定 Lean 4.19.0 和 mathlib v4.19.0。有限证书的检查计算量较大。部分证明使用 native_decide，因此公理审计包含 Lean.ofReduceBool。自动复验及通过后发布的记录见本仓库的 Graham R156 工作流和 R156-AUDIT.log。
