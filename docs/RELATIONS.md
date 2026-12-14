# 文本关系字段

关系只描述定位、声明和模块，不存书中正文。

`statement-relations.json` 的 kind 区分编号清单、编号证明升级、陈述细化、补充陈述和部分结果。页码用于定位，declaration/declarations 为 Lean 完全限定名，source_path 和 published_sha256 指向实际公开源码。status 原样保留历史索引标签；没有状态的部分条目也不自动赋予已证明状态。

编号统计对 item 去重，并仅合并 baseline_proof_upgrades 中明确记录的升级。补充、部分、细化和候选扩展可能重叠；候选 V421 索引中的局部扩展不能提升为全局全书定理。

`sources.json` 的 chapter_hint 从文件名或导入推断，仅用于源文件导航；准确章节定位以陈述关系的章节和节号为准。历史源路径是包内逻辑路径，不是用户本机路径。

`import-relations.json` 每条是公开 source 文件到一个 imports 模块名的有向关系；历史版本之间可能同名，不能将所有边理解为同一个可构建模块图。

`historical-verification.json` 只提取原回执哈希、包名、版本、Lean/Mathlib 标识以及模块验收的退出码等字段，不复制报告、聊天记录或书籍内容。它没有取代实际冷构建与传递公理审核。

## 2026-12-12 归档批次

新增记录用 batch 标识批次，role 区分每日与历史补档、源码与审计脚本。audit_snapshot 是独立留存的审计脚本。recovery-20261212.json 记录来源归档的 SHA-256 和本次按内容去重后新增的文件数量。部分归档的全部源码都已存在。本次未发布编译缓存、报告、归档原包或 Drive 私有链接。

## 2026-12-14 归档批次

本批沿用 batch 和 role。文件名只给出作业编号时，homework_hint 记录该编号，chapter_hint 留空。作业编号与讲次分别统计。归档哈希、各包新增数和上游确认时间见 [recovery-20261214.json](../data/recovery-20261214.json)。
