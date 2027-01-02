# 葛立恒几何 Ramsey 问题的 Lean 验证

当前结论为 **14 ≤ N* < tower 3 36249**。准确的形式化陈述见下式

    GrahamR.combined_bounds : 14 ≤ Nstar ∧ Nstar < tower 3 36249

这里 tower 0 x = x，tower (k+1) x = 2^(tower k x)，所以右端为 2^(2^(2^36249))。Nstar 是任意二着色均含单色共面 K4 的最小立方体维数。几何共面性由实坐标仿射相关性定义。monoPlane_iff_monoRect 证明其与矩形表述等价。Nstar 的精确值仍未确定。

上界由 GrahamR.CompactResult.compact_upper_bound 给出，并推出 Furukawa 2026 年的维数界。下界形式化了 Youn 的十三维避色构造。相关文献见 [Koki Furukawa](https://arxiv.org/abs/2612.14694v2) 和 [Inseop Youn](https://www.alphaxiv.org/abs/2612.geometric-ramsey-lower-bound)。本项目上界采用独立的有限证书与物理槽位计数路线。结果尚未经过同行评审，不声称上界最优。

## 复现

安装 elan、Python 3 和 C 编译器。下载全部 source.tar.xz.part* 文件、lower-overlay.tar.gz 和校验表到同一目录。在该目录运行

    cat source.tar.xz.part* > source.tar.xz
    sha256sum -c ARCHIVE_SHA256SUMS
    sha256sum -c LOWER_ARCHIVE_SHA256SUMS
    mkdir verified-source
    tar -xJf source.tar.xz -C verified-source
    cd verified-source
    sha256sum -c SHA256SUMS
    tar -xzf ../lower-overlay.tar.gz
    sha256sum -c LOWER_SHA256SUMS
    lake update
    lake exe cache get
    python3 build_combined.py

项目使用 Lean 4.19.0 和 mathlib v4.19.0。构建脚本逐个编译依赖并运行 Audit.lean 和 AuditLower.lean。可设置 WORKERS=2 提高并行度。首次编译包含大量有限证书，需预留时间、磁盘和内存。有限判定使用 native_decide，依赖 Lean 原生计算的信任机制。审计输出列出定理的公理依赖。

## 文件与核验

上界归档包括完整的项目依赖、有限表、构建脚本和 SHA256SUMS。补充包包括下界、总定理、原始轨道代表、展开程序和独立 C++ 核验程序。可在解压后运行 python3 lower/expand.py、python3 lower/generate.py 和 python3 lower/make_routes.py 重新生成下界标签。交叉检查说明见 README_lower.md。

上界利用稳定矩形块、槽位覆盖、局部容量证书和严格整数预算。下界将任意共面四点归约为坐标不交矩形，并排除单色六边。早期目录中的条件候选及历史报告保留作研究记录。当前验证结论以归档源码及审计为准。

核心证明的阅读副本位于 review/。实际构建请使用归档内的完整源码。
