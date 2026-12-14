# A402125 形式化状态

**原题 d = 1 的收敛猜想已通过 Lean 4.19.0 的编译和内核重放。** 主定理 `Age.A402125` 不需要额外假设。证明从无限牌堆的逐步更新出发，未假设频率存在极限。

## 题意与下标

[牌堆定义](Pile.lean) 中的牌号、位置和读牌次数下标从 0 开始，时间从第 1 步开始。`card n + 1` 是题面第 `n+1` 步的牌号。`C r t` 是前 `t` 步中至少读过 `r+1` 次的牌数。`b r` 对应论文中的 $b_{r+1}$，`H r` 对应 $H_{r+1}$。

| 结论 | Lean 定理 |
| --- | --- |
| 前 t 步中出现过的牌号恰好构成起始区间，去重后共有 C₁(t) 张 | `Age.labels_seen`、`Age.distinct_eq` |
| 非负初值下，Somos 递推在 λ 以下收敛到小于 1 的值，在 λ 处趋于 1，在 λ 以上趋于正无穷 | `Age.somos_step`、`Age.somos_below`、`Age.somos_critical`、`Age.somos_above`、`Age.somos_unique` |
| 归一化权重的总和为 1，正初值唯一 | `Age.b_hasSum`、`Age.normalized_unique` |
| 新牌比例 K(t)/t 趋于 λ | `Age.A402125` |
| 任一固定次数的频率趋于相应的权重 | `Age.frequency_limit` |
| 所有次数的绝对误差之和趋于 0 | `Age.empirical_sum`、`Age.error_sum`、`Age.distribution_limit` |
| 固定 r 时，牌号 j 与其第 r 次读牌时刻之比趋于 $b_r$ | `Age.reading_time_limit` |
| $r(1-H_r)\to 2$ 且 $r^2 b_r\to 2$ | `Age.rest_asymptotic`、`Age.weight_asymptotic` |

## 证明结构

1. [Pile](Pile.lean)、[Clock](Clock.lean)、[Tail](Tail.lean) 由位置更新证明逐层读牌顺序、相邻层计数复合关系，以及有限时刻的尾界。尾界比原稿宽，仍足以排除正比例的质量转移到无限高层。
2. [Profile](Profile.lean) 和 [Threshold](Threshold.lean) 以所有部分和均不超过 1 的初值集合的上确界定义 λ。若端点部分和的极限小于 1，由有限步递推的连续性和后续迭代的界可适当增大初值，产生矛盾。
3. [Scaling](Scaling.lean) 沿任意趋向无穷的超滤子取缩放计数的逐点极限。离散增量界保证极限曲线单调且为 1-Lipschitz，也保证复合式中变化的时间参数可以传到极限。尾界给出时刻 1 处各层之和为 1。
4. [Energy](Energy.lean) 和 [Rigidity](Rigidity.lean) 以有限分割成本的上确界定义熵。部分和的熵减去该层的熵，从 0 开始单调增加，同时上界趋于 0。于是每层偏差为零，时刻 1 处的部分和满足权重递推。`Age.Curves.identify` 确定了每一层的极限。对每个超滤子结果相同，因此得到通常的时间极限。
5. [Convergence](Convergence.lean) 先证明经验频率与极限频率逐项取较小值后总和趋于 1，再用 $|x-y|=x+y-2\min(x,y)$ 推出 ℓ¹ 收敛。`Age.error_sum` 对每个正时间证明误差级数确实可求和。
6. [Asymptotic](Asymptotic.lean) 用相邻项之差等于一个平方的恒等式，夹出 $b_{r+1}/(1-H_r)^2\to 1/2$。对剩余质量取倒数，再对相邻差分取平均，得到尾部渐近式。

## 核验与范围

运行方法见 [README](README.md)。本次使用 `python verify_full.py --cached`，在空输出目录中重编译 11 个本地模块，检查 26 份公理报告，并重放 495 个本地声明。报告中只出现 `propext`、`Classical.choice` 和 `Quot.sound`。详见[复验日志](verification.txt)。

本工程证明的是原题 d = 1 的极限与频率尾部渐近式。论文中 d ≥ 2 的推广、关于有限时间误差的显式收敛速率和 λ 的十进制数位未在此工程中验证。
