# 七圈补图香农容量新下界 $\Theta(\overline{C_7}) \ge \sqrt{1+\sqrt{10}}$ 论文与 Lean 4 形式化整合包

本整合包完整收录了 MathLingo / CEML-CCM 项目关于七圈补图 $\overline{C_7}$ 香农容量新下界及其二阶残余核精确最优性的**学术论文 PDF**、**XeLaTeX 源码与高清矢量插图**、**纯 Lean 4.36.0 Core 双侧形式化证明代码**，以及**零第三方依赖 Python 复验工具**与 **SHA-256 完整性清单**。

## 核心数学成果

1. **原侧全阶构造定理（`lean/CertBarC7WorldRecord.lean`）**：
   - 利用残余诱导子图分解 $K_1 \sqcup Q_{24} \hookrightarrow \overline{C_7}^{\boxtimes 2}$（其中 $Q_{24} := \overline{C_7}^{\boxtimes 2} \setminus N[(0,0)]$，24 顶点）及 10 元见证集 $W_{10} \subset Q_{24}^{\boxtimes 2}$、3 元见证集 $W_3 \subset Q_{24}$；
   - 对**任意 $N \in \mathbb{N}$** 构造 $\overline{C_7}^{\boxtimes 2N}$ 中的显式零差错码 `liftCode N`，精确规模 $\mathrm{binomCap}(N) = a_N + 3 b_N$（其中 $(1+\sqrt{10})^N = a_N + b_N\sqrt{10}$）；
   - 有限次幂即严格超越既有公开记录：$d = 8$ 时 $\alpha(\overline{C_7}^{\boxtimes 8}) \ge 293 > 17^2$（超越 Bohman–Holzman 2003）；$d = 16$ 时 $\alpha(\overline{C_7}^{\boxtimes 16}) \ge 87{,}785$ 且 $87{,}785^5 > 35^{16}$（即 $2.036872 > 35^{1/5} = 2.036168$，超越 Tomar 2026）；
   - 一致渐近下界：对一切满足 $(p^2 - q^2)^2 \le 10 q^4$ 的正整数 $p, q$ 及一切 $N \in \mathbb{N}$，证得 $9 p^{2N} \le 10 q^{2N} \mathrm{binomCap}(N)$，从而确立：
     $$\Theta(\overline{C_7}) \;\ge\; \sqrt{1 + \sqrt{10}} \;=\; 2.0401660864175684\dots$$

2. **对偶精确最优性定理（`lean/CertQ24OptimalityDual.lean`）**：
   - 构造无分数纯整数 $24 \times 24$ Lovász SOS 证书（$Q=100,\;\mu=330,\;S=200$，残差矩阵最小对角占优裕度 $+24{,}000 > 0$）；
   - 经显式 600 项秩-1 整数平方和与 Kronecker 积半正定性，证得对任意独立集 $S \subset Q_{24}^{\boxtimes 2}$ 必有 $10{,}000 M^2 \le 108{,}900 M \implies M \le 10$，闭合精确最优等式：
     $$\alpha(Q_{24}^{\boxtimes 2}) \;=\; 10.$$

## 整合包目录结构

```text
bar_c7_paper_bundle/
├── paper/
│   ├── BarC7_Shannon_Capacity_Formal_Paper.pdf   # 正式学术论文 PDF（含来龙去脉、完整证明、审计表与代码节选）
│   ├── BarC7_Shannon_Capacity_Formal_Paper.tex   # XeLaTeX 完整源码
│   └── figures/
│       ├── fig1_q24_structure_and_w10.pdf        # 图 1：Q_24 残余剖分与 W_10 双块配对结构
│       ├── fig2_capacity_timeline_and_lifting.pdf# 图 2：有限次幂收敛曲线与历史容量全景图
│       └── fig3_dual_sos_spectrum.pdf            # 图 3：整数矩阵 M_int 与残差严格对角占优裕度
├── lean/
│   ├── CertBarC7WorldRecord.lean                 # 原侧纯构造 Lean 4.36.0 证明（954 行，零 Mathlib）
│   ├── CertQ24OptimalityDual.lean                # 对偶纯构造 Lean 4.36.0 证明（876 行，零 Mathlib）
│   └── verify_lean.ps1                           # 一键 Lean 4.36.0 核验与禁公理拦截脚本
├── certs/
│   ├── q24_lovasz_dual_cert.json                 # 精确 24x24 整数矩阵 M_int 与 Cholesky 因子 R_int
│   ├── emit_q24_dual_lean.py                     # 从 JSON 生成 CertQ24OptimalityDual.lean 的纯标准库脚本
│   └── verify_primal_and_dual.py                 # 零第三方依赖独立 Python 复验器
├── README.md                                     # 本说明文档
└── manifest_sha256.json                          # 全包文件 SHA-256 校验清单
```

## 快速独立复验指南

### 1. 零第三方依赖 Python 双侧校验（耗时 < 0.5 秒）
```powershell
python certs/verify_primal_and_dual.py
```

### 2. Lean 4.36.0 纯内核编译与逐字公理审计（耗时约 35 秒）
```powershell
# Windows（自动调用本地 lean 或 WSL Lean 4.36.0，并拦截 sorryAx / Classical.choice / Lean.ofReduceBool）：
powershell -ExecutionPolicy Bypass -File lean/verify_lean.ps1

# 或在 Linux / macOS / WSL 下直接单文件编译（无需 Mathlib / lake）：
lean lean/CertBarC7WorldRecord.lean
lean lean/CertQ24OptimalityDual.lean
```

## Lean 4.36.0 逐字 `#print axioms` 审计摘要

两份文件编译退出码均为 `0`（0 错误、0 警告），**零 `sorryAx`、零 `Classical.choice`、零 `Lean.ofReduceBool`、零 Mathlib**：

| 文件 | 0 公理（无任何公理） | 仅 `[propext]` | 仅 `[propext, Quot.sound]` |
| :--- | :--- | :--- | :--- |
| `CertBarC7WorldRecord.lean` | `bar_c7_d8_beats_bh`, `bar_c7_d16_beats_tomar_35_fifth` | `w3_*`, `w10_*`, `genMask` | `liftCode`, `bar_c7_d8_293`, `bar_c7_d16_87785`, `asymptotic_capacity_lower_bound`, `concrete_decimal_bound` |
| `CertQ24OptimalityDual.lean` | `hM_symm`, `hM_diag`, `hE_dd` | `hM_nonadj` | `e_sos_exact`, `p_sos_exact`, `lovasz_kron_ineq`, `q24_sq_alpha_le_10` |
