# A402125 的 Lean 证明

[Convergence.lean](Convergence.lean) 中的 `Age.A402125` 证明了原题的新牌比例收敛。

```lean
theorem A402125 : Tendsto (fun t => (K t : ℝ) / t) Filter.atTop (𝓝 lambda)
```

`K t` 直接计算前 `t` 步读到的不同牌号数。`lambda` 由递推定义，[Threshold.lean](Threshold.lean) 证明了它是使 Somos 递推恰好趋于 1 的唯一非负初值。牌堆按相邻两次读牌的时间差插回，首次读牌时上次时刻取 0。

还可直接查看 `Age.distribution_limit` 的 ℓ¹ 收敛、`Age.reading_time_limit` 的读牌时刻极限，以及 [Asymptotic.lean](Asymptotic.lean) 中的 `Age.weight_asymptotic`。范围与证明结构见[形式化状态报告](FORMALIZATION_STATUS.md)。

## 复验

安装 Python 3.11 或更高版本、Git 和 Lean 工具链管理器 elan 后，在本目录运行以下命令。首次构建需要取得锁定的依赖。

```powershell
python verify_full.py
```

已有 `.lake/packages` 及其编译缓存且 `lean --version` 为 4.19.0 时，可直接离线运行以下命令。

```powershell
python verify_full.py --cached
```

两种模式都会在新建的临时目录中逐个编译本地模块，编译时将警告视为错误。然后检查 [AgeDeck.lean](AgeDeck.lean) 中 26 个定理的公理依赖，使用 [Replay.lean](Replay.lean) 在只导入外部依赖的环境中重放本地声明。结果和源码 SHA256 会写入 [verification.txt](verification.txt)。

上级目录的 `Core.lean` 使用另一套 Lean 工具链，本工程不依赖它。
