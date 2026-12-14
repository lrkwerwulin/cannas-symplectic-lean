# Cannas Symplectic Lean

Ana Cannas da Silva《Lectures on Symplectic Geometry》相关的 Lean 4 研究库：保留可导入的主工程，公开已经找回的增量源码，按 30 讲提供结果导航与完成状态。

**全书形式化尚未完成。** 当前发布是源码和关系索引整理，不是一次新的全库内核验收。`kernel_proof_checked` 等标签来自历史索引与验证记录；定义和命题的类型检查不等于定理证明。

## 2026-12-14 源码更新

本次从 13 个增量包中新增 **2,921 份待整合源码**和 **1,183 份审计脚本**。其中 2,636 份源码按讲次归档，285 份按作业编号单列。按 SHA-256 去重后，来源清单共收录 **10,409 份 Lean 文件**，其中待整合源码 **7,148 份**。

最新包的时间为北京时间 12 月 14 日 16:57:44。上游清单仍有 1 个工作包待核验，完整性确认截至北京时间 12 月 13 日 04:59:06。本次保留源码原始字节，未更改主库入口和教材编号证明状态。

[本次章节与作业导航](docs/recovery-20261214.md) · [归档哈希与分类统计](data/recovery-20261214.json) · [源码校验表](SOURCE-SHA256SUMS) · [上次更新](docs/recovery-20261212.md)

## 当前覆盖

编号清单有 **163 个不同条目、164 次出现**。合并历史索引中明确记录的编号证明升级后：**19 项记为已证明、69 项为定义类型检查、75 项为命题类型检查**。此外，补充索引有 **259 行**（166 行记为已证明、27 行定义、66 行命题），部分结果索引有 **362 行**。这些口径互有交叉，不能相加为完成的定理数量，也不能据此给出全书证明百分比。

主库含 **659 个历史模块**。`extensions/` 保存后续待整合增量，`source-history/` 保存其余不同历史版本；所有已有 Lean 内容按 SHA-256 去重。它们提供恢复与继续研究的材料，不能直接当作一个已经构建通过的合并工程。

下表“编号 证/定义/命题”和“补充 证/总”均为历史索引口径。“增量”是源文件数，不是新增定理数。

| 讲与导航 | 编号总数 | 编号 证 / 定义 / 命题 | 补充 证 / 总 | 部分结果行 | 增量源码 | 状态 |
|---|---:|---:|---:|---:|---:|---|
| [01 · Symplectic Forms](docs/chapters/01.md) | 7 | 1 / 6 / 0 | 1 / 1 | 0 | 2 | 部分完成 |
| [02 · Symplectic Form on the Cotangent Bundle](docs/chapters/02.md) | 2 | 2 / 0 / 0 | 3 / 4 | 0 | 2 | 部分完成 |
| [03 · Lagrangian Submanifolds](docs/chapters/03.md) | 8 | 0 / 4 / 4 | 1 / 4 | 0 | 17 | 部分完成 |
| [04 · Generating Functions](docs/chapters/04.md) | 3 | 0 / 3 / 0 | 2 / 5 | 5 | 33 | 部分完成 |
| [05 · Recurrence](docs/chapters/05.md) | 4 | 1 / 0 / 3 | 2 / 2 | 0 | 161 | 部分完成 |
| [06 · Preparation for the Local Theory](docs/chapters/06.md) | 8 | 0 / 3 / 5 | 1 / 4 | 0 | 156 | 部分完成 |
| [07 · Moser Theorems](docs/chapters/07.md) | 4 | 0 / 1 / 3 | 0 / 1 | 0 | 79 | 部分完成 |
| [08 · Darboux-Moser-Weinstein Theory](docs/chapters/08.md) | 6 | 0 / 0 / 6 | 0 / 0 | 0 | 24 | 部分完成 |
| [09 · Weinstein Tubular Neighborhood Theorem](docs/chapters/09.md) | 7 | 0 / 2 / 5 | 1 / 17 | 4 | 96 | 部分完成 |
| [10 · Contact Geometry](docs/chapters/10.md) | 5 | 1 / 2 / 2 | 2 / 3 | 3 | 50 | 部分完成 |
| [11 · Contact Dynamics](docs/chapters/11.md) | 3 | 0 / 1 / 2 | 3 / 12 | 10 | 925 | 部分完成 |
| [12 · Almost Complex Structures](docs/chapters/12.md) | 9 | 1 / 4 / 4 | 3 / 6 | 0 | 23 | 部分完成 |
| [13 · Compatible Triples](docs/chapters/13.md) | 4 | 1 / 1 / 2 | 5 / 13 | 0 | 75 | 部分完成 |
| [14 · Dolbeault Theory](docs/chapters/14.md) | 4 | 0 / 4 / 0 | 4 / 5 | 5 | 111 | 部分完成 |
| [15 · Complex Manifolds](docs/chapters/15.md) | 4 | 0 / 2 / 2 | 6 / 7 | 12 | 13 | 部分完成 |
| [16 · Kähler Forms](docs/chapters/16.md) | 8 | 0 / 3 / 5 | 7 / 11 | 5 | 120 | 部分完成 |
| [17 · Compact Kähler Manifolds](docs/chapters/17.md) | 4 | 0 / 1 / 3 | 7 / 16 | 23 | 235 | 部分完成 |
| [18 · Hamiltonian Vector Fields](docs/chapters/18.md) | 12 | 0 / 6 / 6 | 7 / 13 | 4 | 187 | 部分完成 |
| [19 · Variational Principles](docs/chapters/19.md) | 3 | 0 / 1 / 2 | 8 / 17 | 4 | 111 | 部分完成 |
| [20 · Legendre Transform](docs/chapters/20.md) | 10 | 5 / 5 / 0 | 9 / 9 | 12 | 35 | 部分完成 |
| [21 · Actions](docs/chapters/21.md) | 6 | 0 / 5 / 1 | 6 / 9 | 5 | 92 | 部分完成 |
| [22 · Hamiltonian Actions](docs/chapters/22.md) | 3 | 0 / 3 / 0 | 8 / 9 | 5 | 90 | 部分完成 |
| [23 · The Marsden-Weinstein-Meyer Theorem](docs/chapters/23.md) | 8 | 2 / 1 / 5 | 0 / 0 | 28 | 47 | 部分完成 |
| [24 · Reduction](docs/chapters/24.md) | 2 | 0 / 1 / 1 | 15 / 16 | 38 | 369 | 部分完成 |
| [25 · Moment Map in Gauge Theory](docs/chapters/25.md) | 6 | 0 / 6 / 0 | 25 / 27 | 38 | 133 | 部分完成 |
| [26 · Existence and Uniqueness of Moment Maps](docs/chapters/26.md) | 5 | 0 / 0 / 5 | 18 / 24 | 33 | 134 | 部分完成 |
| [27 · Convexity](docs/chapters/27.md) | 4 | 0 / 1 / 3 | 4 / 4 | 12 | 439 | 部分完成 |
| [28 · Classification of Symplectic Toric Manifolds](docs/chapters/28.md) | 2 | 0 / 1 / 1 | 6 / 6 | 24 | 1249 | 部分完成 |
| [29 · Delzant Construction](docs/chapters/29.md) | 4 | 4 / 0 / 0 | 9 / 9 | 10 | 506 | 部分完成 |
| [30 · Duistermaat-Heckman Theorems](docs/chapters/30.md) | 8 | 1 / 2 / 5 | 3 / 5 | 82 | 1185 | 部分完成 |

## 使用

固定环境为 **Lean 4.31.0**，Mathlib **`fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`**，以 `lean-toolchain` 和 `lake-manifest.json` 为准。

```sh
git clone https://github.com/lrkwerwulin/cannas-symplectic-lean.git
cd cannas-symplectic-lean
lake exe cache get
lake build CannasHarness.CodexAIGCBookStatementSupplement
lake build CannasHarness.CodexAIGCChapter03CotangentFiberLagrangian
lake env lean --trust=0 AuditFiber.lean
```

现有源码的两个构建目标分别来自历史主聚合与余切纤维增量。新增 `CannasHarness.lean` 为二者提供共同导入入口；该入口在本次发布时尚未重放。完整的复验方法、历史记录的局限与增量整合方式见 [构建说明](docs/BUILD.md)。

## 文本关系与来源

- [陈述关系](data/statement-relations.json)：书中编号/节号/页码 → Lean 声明 → 模块和源文件哈希。
- [导入关系](data/import-relations.json)：每份公开源码的模块依赖。
- [来源清单](data/sources.json)：内容去重后的源码、章节提示、历史包名与逻辑路径。
- [历史验收元数据](data/historical-verification.json)：经过字段筛选的历史回执，不含原始报告正文。
- [发布统计](data/publication-summary.json)与 [关系字段说明](docs/RELATIONS.md)。

这些关系只保留定位和技术元数据。仓库不分发 Cannas 的书稿、PDF、TeX、正文转录或书中图片，也不分发依赖源码和编译缓存。原书与勘误的外部链接见 [引用与许可](NOTICE.md)。

## 验证与贡献

发布检查核对源码哈希、主库本地导入闭包、关系定位和公开文件边界。GitHub 的 Source integrity 检查只表示这些检查通过，不表示 Lean 全库已经通过编译。新增结果请附精确声明、来源定位、依赖版本、构建日志与传递公理审计，并注明完整结果或条件化/局部结果。

本仓库的原创形式化源码、整理脚本和关系元数据按 [MIT License](LICENSE) 开源；第三方依赖遵循各自许可证，书稿版权属于其权利人。
