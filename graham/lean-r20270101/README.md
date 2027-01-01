# 最新已验证结果

Lean 已证明 `Nstar ≤ twr_5(2112) < twr_9(1) = 2 ↑↑ 9`。详见 [平行边证明](PARALLEL-BOUND.md)。下文保留此前的条件路线记录。

# 葛立恒几何 Ramsey 问题的 Lean 形式化

本项目记录 2027-01-01 研究进展。候选界为

$$
N^* < 2^{2^{2^{16009}}}.
$$

**全局证明尚未闭合。** 现有 Lean 文件证明几何、有限检查、计数和条件归约。候选界仍依赖从实际染色构造完整分离记录的步骤。不能把条件定理当成无条件的上界证明。

## 已形式化的内容

| 文件 | 内容 |
| --- | --- |
| `GrahamR/Geometry.lean` | 二进制顶点的共面与矩形刻画 |
| `GrahamR/DimensionSelection.lean` | 同时选出对全部物理边选择稳定的三个矩形块 |
| `GrahamR/Normalize.lean` | 单个前缀的内部码规范化 |
| `GrahamR/WalkNormalization.lean`、`WalkFaces.lean`、`FaceBits.lean`、`WalkRule.lean` | 六步颜色型、共面关系与码位转移 |
| `GrahamR/CycleCoverage.lean` | 1024 个规范内部码的覆盖检查 |
| `GrahamR/Weights.lean`、`Averaging.lean`、`WalkCover.lean` | 六步图证书及加权计数 |
| `GrahamR/FiveCube.lean`、`PhysicalExtraction.lean` | 五维子立方体的物理嵌入与内部颜色规范化 |
| `Graham/KeyResolution.lean`、`KeyColour.lean`、`EdgeExtraction.lean` | 从边键恢复前缀和方向，由稳定颜色提取局部证书 |
| `Graham/MaskTransport.lean`、`MaskedExtraction.lean`、`VerticalProfile.lean` | 掩码合并、切片颜色一致性与局部证书迁移 |
| `GrahamR/PhysicalMasked.lean`、`PhysicalCompatibility.lean` | 从物理角点与切片一致性构造两层相容证书 |
| `GrahamR/PhysicalFamily.lean`、`PhysicalRecords.lean` | 物理前缀族的容量界与记录单射条件 |
| `GrahamR/PhysicalJoint.lean` | 两个物理前缀族的联合记录单射 |
| `GrahamR/CapacityRecords.lean` | 单侧与联合容量对记录的约束 |
| `GrahamR/BudgetData.lean`、`Budget.lean`、`GridBudget.lean` | 432 行整数预算、双计数与密度界 |
| `Graham/CapacityData.lean`、`CapacityCoverRUP.lean` | 内部码 1902 的语义对应与具体覆盖正确性 |
| `Graham/CapacityFinal.lean`、`CapacityTrim0.lean` 至 `CapacityTrim3.lean` | 码 1902、颜色 true 的局部容量界 4 |
| `GrahamR/ConcreteCapacity.lean` | 该容量界在物理前缀族中的应用 |
| `Graham/ProfileCoverRUP.lean` | 将轮廓覆盖转化为可重放的 RUP 反证 |
| `Graham/ExampleCertificate.lean` | 一个实际六边约束实例的语义对应和 RUP 反证 |
| `GrahamR/Tower.lean` | 维数小于三层塔的整数估计 |
| `GrahamR/BudgetAssembly.lean` | 从分离记录到候选上界的条件定理 |

## 还需证明

- 从实际稳定块和各前缀的选择，构造覆盖所有事件的记录及其单射。现已证明记录碰撞若产生满足内部规范化和掩码切片一致性的物理前缀族，则与容量界矛盾。尚未为预算中所有事件构造这些物理数据。
- 将全部容量证书与本轮预算中的各事件逐一对应。码 1902、颜色 true 的局部容量界 4 已通过覆盖与四类反证检查。其他编码及其预算事件仍需对应验证。
- 证明每个未覆盖的前缀都满足六步码图假设，并将标记次数与预算事件对应。

上述缺口是数学归约的一部分。已经检查的有限码图和整数预算本身不足以推出无条件的候选界。

## 编译与审计

需要 Lean 4.19.0、Lake 和对应的 mathlib。

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` 打印关键定理的公理依赖。有限检查使用 `native_decide`，因此依赖 Lean 的原生计算信任机制。具体依赖以审计输出为准。大表的编译需要一定内存和时间。

重建生成文件可运行

```sh
python3 scripts/generate_cycle.py
python3 scripts/generate_example.py
python3 scripts/generate_capacity.py
python3 scripts/generate_cover_rup.py
python3 scripts/embed_cover_trace.py
python3 scripts/trim_capacity.py
python3 scripts/generate_trim_lean.py
```

码图输入在 `data/cycle-input.json`，实例的 RUP 轨迹在 `data/example.rup`。生成脚本只用 Python 标准库。生成结果由 Lean 重新检查。预算数据直接由 Lean 的整数判定核验。具体覆盖的 RUP 轨迹保存在 `data/capacity-cover.rup`。四份反证的裁剪索引和轨迹保存在 `data/capacity-trim.json`，由 Lean 重放。

## 来源

几何与局部语义的部分基础代码改编自本仓库 GrahamLean 检查点，提交 `e3bcff9a9cb99f832aac3139898fc66566219e6d`。六步码图及预算来自 2027-01-01 的完整前缀研究。这里保留条件结论，未声称该候选界最优。

## 本轮进展

新增物理轴、物理步嵌入和重复前缀的证明。每个前缀可以选取按端点排序的异色物理边，并取得六个归一化内部码。异常集合通过「步号、三条物理边、内部码」的单元素纤维计数，大小至多 1327104。非异常前缀在每一步都有另一个同标签前缀，由此得到可行轮廓和六个循环节点。相邻节点的共同面关系也已通过 Lean 检查。

新增 `PhysicalAxes`、`PhysicalWalk`、`WalkEmbedding`、`PrefixRepeats`、`PhysicalRepeats`。另有 `WalkSharedFace`、`SingleEvent`、`JointEvent`、`EventAssembly` 和 `WalkEventCoverage`，分别处理共享面、物理记录分离及条件预算归约。详见 `Audit.lean` 的公理审计。

**仍未完成全局定理。** 当前六步节点针对每个前缀的一组选边构造。尚需将所有异色选边的平均计数、阻塞事件及标记事件的物理实现与 432 行预算的事件索引接合，并核验全部更新后的局部容量。现有 `bound_of_walk_event_reduction` 仍以几何归约为假设。候选界保持条件性。

## 物理槽位与进一步的条件预算

本轮将每个前缀的一组选边扩展为全部物理三边组。对每个非异常前缀，同时得到全部六步的循环节点及公共面关系。异常集合仍至多 1327104。槽位计数使用 2592 个单槽、6480 个相邻双槽、1296 个标记槽。新增的物理构造分别给出单槽和双槽的记录分离所需嵌入，双槽使用交换坐标后的公共面。

整数预算的局部搜索将候选参数从 8000 改为 7999，得到条件候选 `N* < T_3(16007)`。此预算的 432 行整数不等式和严格总预算已由 `Budget7999` 检查。槽位到原预算行的索引见 `EventRowsData`。新参数的行索引与物理槽位还需接入最终总定理。

**尚未完成无条件上界证明。** 仍须验证所有更新后的单槽和双槽局部容量及覆盖证书，并把各槽的证书、前缀布局与总计数定理合并。现有构造以这些证书为输入，不能据此声称候选界已经成立。

`PhysicalSlotReduction` 将物理前缀布局、异常数界与全局计数接合。定理 `physical_slots_impossible` 以逐槽物理实现及费用求和等式为输入。单槽和双槽构造位于 `PhysicalSingle` 与 `SlotJoint`。目前该定理仍有上述输入，尚未推出无条件的 `Forces`。

## 新的条件候选 16003

对每行参数重新搜索后，`p=7997` 的整数预算通过检查，得到条件候选 `N* < T_3(16003)`。相比之下，所试的 `p=7996` 预算未通过。此搜索的范围和容量模型限制了结论，尚不能据此断言最优。

`Budget7997` 检查新预算的 432 行和严格不等式。`RefinedSlots` 检查新旧行的类型、字母表大小与重数一致，并给每个槽位赋予新行。`PhysicalSlotReduction7997` 将物理槽位归约到新预算。`Global7997.bound7997_of_slots` 仍以物理槽位实现和费用求和等式为假设。

费用求和现已由 `RefinedCost` 核验，并与 `Refined7997.row` 接合。运行 `python3 scripts/verify_refined_budget.py` 可独立检查整数预算。`bound7997_of_geometry` 的唯一显式假设是 `SlotGeometry7997`，即对齐的物理立方中存在所需的逐槽实现。该假设尚未从全部局部容量证书构造出来，因此 16003 仍是条件候选。

`DepartingSingle` 还给出离开侧单槽的交换坐标构造，与 `PhysicalSingle` 的进入侧及 `SlotJoint` 的相邻双槽构造对应。最终定理仍要求提供所有槽位的实际容量与覆盖证书及其布局接合。

更多未完成事项见 `FORMALIZATION_STATUS.md`。可运行 `python3 scripts/search_refined_budget.py 7997 7996` 重做有限范围的整数搜索。
