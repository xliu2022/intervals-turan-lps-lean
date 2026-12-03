# Intervals of hypergraph Turán densities

本工程形式化 Xizhi Liu 与 Oleg Pikhurko 的 Theorem 1.1。对每个整数 $r\ge 3$，存在 $\delta_r>0$，使 $[1-\delta_r,1]$ 中每个实数都是某个禁止 $r$-图族的普通 Turán 密度。禁止族可以是无限族。[论文](https://arxiv.org/abs/2605.25914)

## 定理入口

原论文路线的入口是 [Unconditional.lean](IntervalsTuran/OriginalProof/Unconditional.lean)。以下两个声明给出同一结论。第一个使用论文命题的缩写，第二个展开禁止族和普通 Turán 密度。

```lean
import IntervalsTuran.OriginalProof.Unconditional
open IntervalsTuran

#check OriginalProof.main_theorem
#check OriginalProof.ordinary_density_terminal_interval

example : MainTheoremStatement := OriginalProof.main_theorem

example : ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
      ∃ F : Set (FiniteGraph r), SetFamily.turanDensity F = x :=
  OriginalProof.ordinary_density_terminal_interval
```

`IntervalsTuran.OriginalProof.Section2.LPS.sequenceCuspHeckeEigenvalueBound` 对原工程的素数序列 $q_j$ 取 $p=137$、$M=(4q_j)^2$。`sequenceCuspLevel_ne_zero` 和 `sequenceCuspLevel_coprime` 分别提供层数非零和良素数条件。由 $4\mid M$，`GeneralLPS.weightTwoHeckeBound` 给出该层权二尖点形式的真实 Hecke 算子本征值界 $2\sqrt{137}$。接着 `main_theorem_of_lps_cusp_hecke_eigenvalue_bound` 通过原工程的 Fourier 系数估计、LPS 图谱界与第 3–5 节的超图构造得到结论。

可独立使用的 MGG 证明保留在 [Main.lean](IntervalsTuran/Main.lean)，其名称是 `IntervalsTuran.main_theorem`。

## Palomar 提交

[Challenge.lean](Challenge.lean) 沿用已登记的 Turán 区间定理陈述。它只导入 Mathlib，直接用禁止族的归一化极值边数的极限表达普通 Turán 密度。[Solution.lean](Solution.lean) 从 `OriginalProof.ordinary_density_terminal_interval` 取得禁止族，再用极值密度序列的收敛定理证明这个极限。比较目标为 `IntervalsTuran.terminal_interval_of_turan_density_limits`。

提交使用公开仓库 [xliu2022/intervals-turan-lps-lean](https://github.com/xliu2022/intervals-turan-lps-lean)、所核验的完整提交 SHA 和根目录的 [comparator.json](comparator.json)。[formalization.yaml](formalization.yaml) 记录了作者、上游代码、自动化参与和两条证明路线的关系。[GitHub Actions](https://github.com/xliu2022/intervals-turan-lps-lean/actions/workflows/verify.yml) 可对同一提交运行 Palomar 的完整机械预检和项目的证明依赖审计。

## 复现

在有 Git、Python 3.9 或更高版本 和 elan 的环境中解压，进入含有 `lean-toolchain` 的 `intervals-turan` 目录。初次构建需要联网获取固定版本的 Lean 与 mathlib。源码包已包含全部 Turán 与 LPS 专用模块。

```sh
python3 scripts/check_integrated_sources.py
lake exe cache get
lake build
lake env lean verification/integrated/Audit.lean
```

只构建本次比较所用的证明时，可以用 `lake build Solution` 代替上面的 `lake build`。审计程序检查比较目标是否直接调用原论文路线，以及该路线是否调用权二 Hecke 界，并检查传递公理是否属于 `propext`、`Classical.choice`、`Quot.sound`。

## 整合源码包原有的验证记录

2,403 个本地模块全部构建通过。其中 957 个在本次运行中重新编译，1,446 个复用了源码、传递依赖和工具链均匹配的编译缓存。新主定理与展开陈述已分别通过 Lean 类型检查和公理审计。审计读出了证明项中对 Hecke 界与原有 Turán 归约的直接调用。

此外，对两个结论的证明项取传递依赖，将固定 mathlib 以外的 36,781 个声明交给 Lean 内核重新检查。内核接受了两个结论。重放的信任基底是锁定版本的 mathlib 及其依赖。构建后可在 Linux 上运行以下命令重做这项检查。

```sh
bash scripts/replay-proof.sh
```

## 源码与记录

| 路径 | 内容 |
| --- | --- |
| `IntervalsTuran/` 与 `IntervalsTuran.lean` | 可直接构建的工程及总入口 |
| `lean-toolchain`、`lake-manifest.json` | Lean 4.35.0-rc2 与确切的 mathlib 和传递依赖版本 |
| `verification/integrated/` | 本整合版本的验证结果与可执行 Lean 审计 |
| `upstream/intervals_turan_original_route_checkpoint-v4.zip` | 整合前的 Turán 工程原件，含补充项目、历史文档和当时的验证日志 |
| `upstream/LPS1988Ramanujan-Lean-6221bfc.tar.gz` | LPS 仓库固定提交的完整源码，包括上游验证材料和许可证 |
| `upstream/PALOMAR-2026-12-03-000015-v1.json` | LPS 项目的版本 1 登记记录 |
| `SHA256SUMS` | 可在项目根目录用 `sha256sum -c SHA256SUMS` 检查的文件清单 |

整合工程将上游 Hecke 定理及其依赖中的命名空间前缀 `LPS1988` 统一到旧工程的 `IntervalsTuran`。共有 2,276 个上游模块进入这条链，其中 102 个与原工程重合。源码检查程序逐模块核对上游清单的 SHA-256，并验证命名空间替换后的字节与当前文件完全相符。

LPS 源仓库提交为 `6221bfc67d95a3fa9071700016df982da1d6ca7f`。Palomar 条目登记的是上游 LPS 的 PSL 与 PGL 定理。本工程对接的是同一提交中证明的权二 Hecke 界。Turán 定理的本次验证记录见 `verification/integrated/`。[LPS 固定提交](https://github.com/xliu2022/LPS1988Ramanujan-Lean/tree/6221bfc67d95a3fa9071700016df982da1d6ca7f) · [Palomar 条目](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000015&version=1)
