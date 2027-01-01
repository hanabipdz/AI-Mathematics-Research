# Graham–Rothschild 上界形式化状态

当前条件候选为 `Nstar < tower 3 16003`。这里 `tower 3 x = 2^(2^(2^x))`，`Nstar` 的定义见 `GrahamR/Geometry.lean`。

## 已验证

- `PhysicalSlotCover` 给出非异常前缀的槽位覆盖，异常数至多 1327104。
- `PhysicalSingle`、`DepartingSingle`、`SlotJoint` 在给定对应有限覆盖证书和布局的前提下构造物理事件。相邻双槽使用共同的物理边及交换坐标后的公共面。
- `Budget7997` 验证 432 行整数条件与严格预算不等式。`RefinedSlots` 验证行索引及行的类型、字母表大小和重数。`RefinedCost.row_sum` 验证槽位费用求和。
- `FinalConditional.bound7997_of_geometry` 的结论仍以 `SlotGeometry7997` 为假设。该假设要求对每个对齐的选定物理立方构造 `PhysicalSlotRealization7997`。

## 待完成

1. 为新预算所用的每类单槽和双槽建立所需的 `BaseData`、`LocalBound`、`BracketCover` 或 `JointBracketCover`，并证明对应的大小及掩码条件。
2. 将这些证书与 `PhysicalSingle`、`DepartingSingle`、`SlotJoint` 的构造接合到每个槽位的规范前缀布局，证明活动标记与 `slotActive` 一致，从而构造 `SlotGeometry7997`。
3. 对构造出的证据应用 `bound7997_of_geometry`，得到无条件上界。

## 重放

运行 `python3 scripts/verify_refined_budget.py` 检查整数预算。运行 `python3 scripts/search_refined_budget.py 7997 7996` 重做有限范围搜索。搜索限制为每行 `b ≤ min(p, p//t+30)`、`k ≤ 10000`，因此失败结果不能排除其他方法或更大搜索范围。

Lean 使用项目固定的工具链和 mathlib 版本。运行 `lake build` 后执行 `lake env lean Audit.lean` 查看公理依赖。部分有限判定使用 `native_decide`。

`data/slot_capacity_inventory7997.json` 列出 34 个单槽码需求、3440 个双槽码需求和 20 个标记码需求，共涉及 220 个不同循环码。每条的 `row` 是 `budget7997.json` 中的零起始行号。具体物理槽还需乘以相应的槽位数。运行 `python3 scripts/verify_capacity_inventory.py` 可核对需求列表和 Lean 中的索引表。该清单记录待核验的需求，不代表对应的容量已获证明。
