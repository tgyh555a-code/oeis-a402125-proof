# A402125 公开记录核查

**检索结论**　截至 2026 年 12 月 13 日 12:31:20 UTC（丹佛 05:31:20，北京 20:31:20），在下列已检查的公开资料中，未发现对 A402125 原题收敛性的无条件证明或反例。这个时刻是最后一轮响应里的最晚时间。各查询有各自的时间戳，并不覆盖 13 日余下的时间。检索不能证明全球首证或独占性。

## 原问题与已知结果

1. 从 OEIS 猜想条目中初选 8 个候选，逐项检索的请求保存在 [screen.json](screen.json)。[按 conjecture A402125 检索](https://oeis.org/search?q=conjecture+A402125&fmt=text)返回 4 条，[快照](sources/A402125-entry.txt)第一条为原题。另三条为 A402446、A402447 和 A402664。
2. [原条目](https://oeis.org/A402125)明确写有 “Conjecture: K(t)/t converges.”。第 7 版时间为 2026 年 11 月 18 日。[历史页](https://oeis.org/history?seq=A402125)的早晚两次记录差异仅在全站更新时间和网页脚本。[原始条目](sources/A402125.txt)与[末轮条目](refresh-20261213T123043Z/entry.txt)逐字节相同。
3. Alper Ferudun 的 [A402125 笔记命题 2.9](https://oeis.org/A402125/a402125.txt)证明下极限和上极限夹住 λ。若极限存在，其值和各条极限射线的斜率都已确定。λ 的数值、读牌顺序、基本计数式均有前人成果。
4. [A402446 笔记](https://oeis.org/A402446/a402446.txt)第 7 节给出二倍规则的计算机辅助证明。第 10、14 节保留一倍规则，第 14 节还有 “Nothing proved here resolves this conjecture.”。该节另问二倍规则的误差能否优于小 o 线性界。此次证明稿第 7 页给出一个幂次界。作者这两份笔记的首次与末轮快照各自完全相同。
5. 初筛中已有公开结果或主张的例子包括 [A395835 的 12 月 12 日提交](https://github.com/lean4human/L4H-20261210-121355-E1D2-hanna-a395835-first-negative-coefficient-infinitude/commit/585a800b09b8a784d252e7a5e6952022f38616f9)、[A395111 的反例提交](https://github.com/elinalise-dragonroad/open-math-agents/commit/022047cbdc80d636a759a45a13961ffb924fd82f)及 [A395802 相关的预印本](https://doi.org/10.5281/zenodo.24767313)和[证明仓库](https://github.com/rangergGod/a395802-trihexagonal-shells)。这里仅记录筛除理由，未对这些证明作正确性裁定。

## 时间与范围

重点查 2026 年 12 月 11—13 日，并做不限起始日期的检索。GitHub 同时查 11—13 日和扩展窗口，末轮按 UTC 日期放宽为 10—14 日。arXiv 的末轮日期过滤从 10 日 16:00 UTC 至 14 日 06:59 UTC，兼顾北京和丹佛的日期边界。未来时段不会产生有效覆盖。GitHub 的提交日期、DataCite 的记录创建日期、arXiv 的提交日期含义不同，均不能代替首次公开日期。

| 来源 | 已核查内容及结果 | 证据 |
|---|---|---|
| GitHub | A402125 的提交信息、仓库名与描述及 README（含 fork）、议题及拉取请求、指定日期提交均为 0，相关响应标记为完整。另查相关编号、小数片段、作者及英文描述。 | [指定日期](sources/closing-window.json) · [末轮 URL 与状态](refresh-20261213T123043Z/manifest.json) |
| GitHub 仓库目录 | 检查 13 个相关仓库的文件路径，未发现可指向 A402125 的路径。首轮 3 个连接失败后重查成功。lefttosolve2/open-math-agents 整树截断，另查 proofs 和 statements 两个子树，各有 68,776 和 47,039 条路径，均未截断。 | [首轮摘要](trees.json) · [重查摘要](trees-retry.json) |
| arXiv | 以三个题号、两个小数前缀及 flashcard games、throwback sequences 查到 1 篇旧文。近期主题组合查到 0 篇。另以 infinite deck、age-dependent reinsertion、Alper Ferudun 查到 9 条，标题和摘要未指向同题。 | [编号与主题](refresh-20261213T123043Z/ax-id.xml) · [日期](refresh-20261213T123043Z/ax-date.xml) · [扩大检索](refresh-20261213T123043Z/ax-topic.xml) |
| DataCite | A402125、A402446、A402447 与 0.399524667、0.636251398 的组合查询为 0。近期主题词查询返回同一项强化学习研究的 2 条记录。按 Ferudun, Alper 检索取回全部 995 条记录的标题，未见同题。含版本记录，不能视作 995 篇独立论文。 | [编号和小数](refresh-20261213T123043Z/dc-id.json) · [日期](refresh-20261213T123043Z/dc-date.json) · [作者查询](sources/dc-alper.json) |
| 其他索引 | Crossref、OpenAlex 和 OpenAIRE 按 A402125 的成功查询均为 0。 | [Crossref](sources/closing-cross.json) · [OpenAlex](sources/closing-openalex.json) · [OpenAIRE](sources/openaire.json) |

## 容易混淆的命中

- Lewis 和 Li 的 [Flashcard games](https://arxiv.org/abs/1210.2419)讨论按读过的次数安排位置。这里的插回深度取决于两次读到同一张牌之间经过的步数。
- Darnell 和 Dribus 的 [Throwback sequences of positive integers](https://cs.uwaterloo.ca/journals/JIS/VOL28/Dribus/dribus4.html)以牌面数字决定位置。另有[重复出现与混合相关记录](refresh-20261213T123043Z/dc-topic.json)和[相关仓库说明](sources/throwback1.md)。这些结果没有给出本题所问的极限。
- 涉及 A268107 的[形式化题面](sources/num-statement.lean)和 [A045761 证明仓库](https://github.com/my-other-github-account/oeis-a045761-proof)涉及幂级数收敛半径。确定同一个常数不足以推出牌堆收敛。

## 局限与复查

GitHub 全站代码 API 返回 401，Zenodo 直接接口返回 403，grep.app 限流。部分宽泛的关键词查询仅有部分结果，多次请求遇到断连或限流。失败或标记不完整的响应均未计作零命中。DataCite 包含许多 Zenodo 记录，覆盖范围仍可能有缺口。仓库路径核查没有检索全部文件正文。标题、摘要及编号检索也会漏掉未收录、尚在公告队列、措辞不同或只写在正文中的证明。

运行 `python check_sources.py` 可离线复核保存的响应哈希和主要查询结果。运行 `python refresh.py` 可在新目录重查主要公开索引。仓库树只保留了查询摘要和当时的引用标识。第三方论文原件可从原刊获取，压缩包仅保留其链接和哈希。快照供本地查验，第三方资料的权利归各自权利人。

[初查](check.json) · [相关题核查](audit.json) · [复查](recheck.json) · [补充检索](extra.json) · [第一轮刷新](refresh-20261213T120725Z/manifest.json) · [交叉复核](closing.json) · [扩大范围的复核](refresh-20261213T123043Z/manifest.json)
