# 葛立恒问题上界的 Lean 交接

当前尚未完成完整形式证明。请先阅读 PROGRESS-20261229-R151.md，
然后查看 Graham/Counting.lean 与 Graham/Reduction.lean 中的三处 sorry。

计数部分可从 ProjectionEvaluation.lean 的整数编码等式出发，
对投影数与联合数建立可执行的分组证书，并证明证书对应实际定义。
几何部分可利用 GeometricProfiles、IncidentEdges、PairedRecords、
PolicyCells 和 CellAssembly 中已经验证的引理。CellGeometry 是所需
数据的结构定义，尚未证明原始着色能产生该结构。

完成后重新构建 Graham 和 Graham/Audit.lean，确认主定理的公理审计
不含 sorryAx。保留所有证书及可复现的编译步骤。
