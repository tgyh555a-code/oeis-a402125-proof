# A402125 · 按时间间隔插回的无限牌堆

[七页中文证明稿](A402125.pdf) · [原猜想](https://oeis.org/A402125) · [公开记录复核](PRIORITY.md) · [英文核心证明](PROOF.md)

## 结论

将无限张牌依次编号为 1、2、3、……。第 t 步取顶牌，若上一次读到它是在第 s 步，就把它插回到上方有 t−s 张牌的位置。首次出现时 s=0。设 K(t) 为前 t 步出现的不同牌数。

**K(t)/t 收敛到 λ = 0.39952466709679946…**。原作者 Alper Ferudun 已确定若极限存在，它只能是这个数。他在 [A402125 的笔记](https://oeis.org/A402125/a402125.txt)和 [A402446 的笔记第 14 节](https://oeis.org/A402446/a402446.txt)中明确留下了收敛性问题。

证明稿还处理任意固定正整数 d 倍的插回深度 d(t−s)。若 Cᵣ(t) 表示已读至少 r 次的牌数，则 Cᵣ(t)/t 正是前 t 步中第 r 次读牌所占的比例。整个频率向量以绝对差之和趋于零的方式收敛到唯一的概率分布，其递推为

$$
H_r=\sum_{i=1}^r b_i,\qquad b_{r+1}=b_r H_r/d,\qquad \sum_{r=1}^\infty b_r=1 .
$$

原题的极限频率满足 $b_r\sim 2/r^2$。d ≥ 2 时尾项按几何速度衰减。d = 2 时新牌比例的收敛性已有 Ferudun 的计算机辅助证明。

## 阅读顺序

- 第 1 至 2 页给出问题、定理和原作者离散恒等式的推广。
- 第 3 页用第 3m、4m 张牌的读牌时差证明一致尾界。它排除了把正比例时间花在越来越高的读牌次数上的可能。
- 第 4 页证明任何极限曲线都必须是直线。用相对熵衡量偏差，逐层求和只剩下一个趋零的上界。至此已解决原猜想。
- 第 5 至 7 页给出另一种定量论证，用嵌套分割和凸性得到以下上界。不主张最优。

令 $D_d(N)=\sum_{r\ge1}|C_r(N)/N-b_r|$。对充分大的 $N$ 有

$$
 D_1(N)\ll\frac{(\log\log N)^{2/3}}{(\log N)^{1/3}},\qquad
 D_d(N)\ll_d\left(\frac{(\log N)^2}{N}\right)^{\frac{\log d}{2\log(8d)}}\quad(d\ge2).
$$

特别地，二倍规则中 $|K(N)-b_1N|\ll N^{7/8}(\log N)^{1/4}$，同一上界对每个次数的计数误差一致成立。这个估计回应了 [A402446 笔记第 14 节](https://oeis.org/A402446/a402446.txt)里关于误差的问题。

## 验证范围与复现

**原题 d = 1 已有完整的 Lean 4.19.0 收敛证明。** [主定理 `Age.A402125`](Full/Convergence.lean) 从无限牌堆的更新规则证明 K(t)/t 趋于 λ，并证明整个分布的 ℓ¹ 收敛和读牌时刻极限。[尾部定理](Full/Asymptotic.lean) 给出 $r^2b_r\to 2$。d ≥ 2 的推广与有限时间收敛速率仍只在书面稿中给出。本文尚无独立同行评审。

复验原题的 Lean 证明时，在本目录运行 `python Full/verify_full.py`。依赖已缓存时的离线命令见 [Lean 工程说明](Full/README.md)。[核验日志](Full/verification.txt) 记录了 11 个本地模块的干净重编译、26 份公理报告和内核重放结果。[形式化状态报告](Full/FORMALIZATION_STATUS.md) 给出定理对照和证明结构。

模拟、独立有限引理和资料核对可用以下命令复验。其中有限引理使用 Lean 4.36.0 和 Std，Python 脚本只需 3.11 以上的标准库。

```powershell
python check.py
python verify_lean.py
python check_sources.py
```

[check.py](check.py) 从原始牌堆直接模拟。对 d=1 执行 100 万步，核对 [OEIS 前 10,000 项](sources/A402125-b.txt)、首页示例和原作者给出的 6 个检查点。另对 d=2、3、5 各执行 10 万步。逐步检查读牌顺序和式 (2)，对 d=1 另检查间隔单调性及 580,826 个时差不等式。对式 (6) 的 792 个有理数样本，把对数分解为质数对数的有理线性组合后精确核对。结果见 [checks.json](checks.json)。这些计算都只作核对。

[Core.lean](Core.lean) 中的五个有限引理另在 Lean 4.36 和 Std 下完成编译和内核重放，日志见 [lean-check.txt](lean-check.txt)。完整收敛证明不依赖这五个引理。

如需从源码生成 PDF，使用含 ctex、Fandol、TikZ 的 XeLaTeX。

```powershell
xelatex -interaction=nonstopmode -halt-on-error A402125.tex
xelatex -interaction=nonstopmode -halt-on-error A402125.tex
```

联网运行 `python refresh.py` 会新建一个检索快照目录，保留历史记录。已提交的检索记录见 `sources/` 与 `refresh-*`。检索结论限于已检查的公开资料，不主张首次证明。
