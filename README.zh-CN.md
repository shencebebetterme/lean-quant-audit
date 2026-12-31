# Lean Quantization Audit · 量化部署审计

找出 U8 × S8 投影中可能饱和的权重配对，检查零点校正，验证拆成两次计算的修复方案。

[English](README.md) · [VNNI 记录与证书](#审计打包后的-vnni-投影) · [修复配对饱和](#快速复现) · [Hexagon 论文](https://hexagonmath.org/2612.12388v1) · [BibTeX](#引用) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **两个 VNNI 累加器的逐块读数都与模型一致，最终点积却多了 21,131。**

[本地 C 测试程序](scripts/vnni_kernel.c)故意在尾块补齐后沿用逻辑长度 37。排查 U8 × S8 点积时，可结合打包字节、寄存器快照和 ONNX Runtime CPU 的独立结果，核对零点补偿使用的长度。

在仓库根目录用 [Lean 4.35.0](lean-toolchain) 和 Python 3.10+ 标准库离线复验。无需支持 VNNI 的处理器或 ONNX 软件包。

```sh
lake build DeploymentAudit.VNNI
python3 -S scripts/vnni.py examples/vnni.json

# 反例，预期退出码 1
python3 -S scripts/vnni.py examples/vnni-bad-count.json
```

| [检查器](scripts/vnni.py)读取的记录 | `crossK` | 原始点积 `raw` | C 输出 | ONNX CPU | 退出码 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [按物理长度计算](examples/vnni.json) | 48 | 25,879 | 37,626 | 37,626 | `0` |
| [沿用逻辑长度](examples/vnni-bad-count.json) | 37 | 25,879 | 58,757 | 37,626 | `1` |

第二份报告给出 **`cross-term count`**。`layout` 和 `replay` 都为真，表示打包正确，按记录的计数也能重现实测结果。

三个 16 字节块中共有 11 个补位。激活与权重分别求和时都包含这些补位，交叉项也须计满 48 项。代入激活零点 113 和权重零点 −17，[误差公式](DeploymentAudit/VNNI.lean#L99)给出 `(37 − 48) × 113 × (−17) = 21,131`。

**将 `crossK` 改为补齐后的长度**，再采集并检查。记录通过后，[Lean](DeploymentAudit/VNNI.lean#L122) 证明，在给定权重和打包规则下，模型对任意等长 U8 输入行都能得到精确的中心化点积。

命令限一行一列，长度 1–128，信任 CPU 采集和解码。输入、证书或内核复验出错时返回 `2`。

[保存与复验证书](#离线复验) · [项目复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-quant-audit)

## 重排后出现饱和

权重零点为 0 时，`lean-audit` 还可以检测[ONNX Runtime 量化指南](https://onnxruntime.ai/docs/performance/model-optimizations/quantization.html#data-type-selection)提到的 U8 × S8 配对饱和风险。它检查所有配对方式，给出[具体反例](examples/Counterexample.lean)，按需生成两次投影加一次求和的[修复图及证书](examples/Report.lean)，再从磁盘读取权重、索引和连线复核。[主定理](DeploymentAudit/Plan.lean)覆盖全部合法 U8 行，允许两次投影分别选择打包顺序。实际运行是否触发饱和取决于硬件和后端选择。

**同一个量化投影，换一种打包顺序，结果会变吗？** 取权重列 `[127, 1, 127, 1]`、激活 `[255, 0, 255, 0]`，激活零点设为 7。按文件顺序检查，相邻的两对都安全。把第 0 项和第 2 项放在一起，两个乘积之和为 64,770，经过有符号 16 位饱和运算后只剩 32,767。扣除零点补偿后，最终输出也少了 **32,003**。

| 实际顺序 | 原投影 | 修复后 | 数学整数参考值 |
| --- | ---: | ---: | ---: |
| `0,1,2,3` | 62,978 | 62,978 | 62,978 |
| `0,2,1,3` | 30,975 | 62,978 | 62,978 |

## 快速复现

使用 Elan 安装 [Lean 4.35.0](lean-toolchain)，准备 Python 3.10 或更新版本。在仓库根目录执行以下命令。处理 JSON 只需 Python 标准库和 Lean 自带的库。

```bash
lake build
out=$(mktemp -d)
./lean-audit check examples/fanout.json --certificate "$out/Failure.lean" || test "$?" = 1
./lean-audit repair examples/fanout.json "$out/fixed.json" --certificate "$out/Report.lean"
./lean-audit check "$out/fixed.json"
./lean-audit verify examples/fanout.json "$out/fixed.json" --require-certificate "$out/Report.lean"
```

第一次检查会发现输出 `y` 有两列不安全。输出 `q` 保持原样。修复报告中的 `"mass":238` 表示残差权重绝对值之和为 238，`"gather_rows":[4,0]` 表示两处投影分别需要保留 4 行和 0 行来计算残差。[稀疏示例](examples/sparse.json)只需取出激活的第 2 和第 3 项，残差绝对值之和为 93。行列编号均从 0 开始。

```bash
./lean-audit run examples/fanout.json examples/rows.json --order 0,2,1,3 > "$out/observed.json"
./lean-audit run examples/fanout.json examples/rows.json --wide \
  --observed "$out/observed.json" || test "$?" = 1
./lean-audit run "$out/fixed.json" examples/rows.json --order 0,2,1,3
```

共比较 12 个输出值，发现 4 处差异。第一处是表中的 `y[0,0]`。将 `observed.json` 换成自己采集的 INT32 输出即可核对一次真实运行。样本一致仅对这批数据成立。

## 离线复核一次 ONNX 部署

[修复后的图](examples/fanout.repaired.onnx)在 ONNX Runtime 1.32.0 CPU 上产生了 12 个 INT32 输出。
只需 Lean 和 Python 标准库，即可同时验证[原始权重](examples/fanout.json)、
[修复权重](examples/fanout.repaired.json)、[输入行](examples/rows.json)和[实测输出](examples/cpu.json)。

```sh
./lean-audit verify examples/fanout.json examples/fanout.repaired.json \
  --rows examples/rows.json --observed examples/cpu.json \
  --require-certificate examples/Observed.lean
```

预期得到 `"cells": 12` 和 `"mismatches": 0`。改用 `--certificate "$out/Observed.lean"`
即可生成新证书。[Capture.agrees](DeploymentAudit/Capture.lean)先把全部实测值与未拆分投影的精确点积对照，
再证明修复后的两个分支无论如何独立打包，这批输入的每个位置都应得到相同的值。
可选集成测试从归档权重重新生成 ONNX 文件，实际执行修复图，并直接验证两份 protobuf 文件。

## 命令说明

| 命令 | 行为 |
| --- | --- |
| `check MODEL` | 分别判断主投影和残差投影在所有配对下是否安全，统计不安全的列数，并为每处有风险的投影给出一个经 Lean 验证的反例。某个分支的误差在一次具体运行中可能被另一分支抵消。 |
| `repair SOURCE NEW` | 计算规范修复方案，写到临时文件，重新读取并用编译后的 Lean 检查器比较全部操作数。通过后发布到新路径，已有文件不会被覆盖。 |
| `compare SOURCE TARGET` | 对照规范修复，检查投影顺序、名称、连线、零点、形状、权重、共享 Gather 索引和 ONNX 接口，报告第一处差异。另一种数学上正确的分解也可能未通过这一严格检查。 |
| `verify SOURCE TARGET` | 比较通过后，重新生成并用 Lean 内核复核具体实例的证明。可同时指定 `--rows FILE` 和 `--observed FILE` 复核一批完整记录。 |
| `observe MODEL.onnx ROWS` | 通过 ONNX Runtime CPU 执行已检查过的图，输出 INT32 批次，可直接传给 `--observed`。这是 `lean-audit` 中唯一会调用真实推理后端的子命令。 |
| `run MODEL ROWS` | 默认按文件顺序模拟饱和运算。`--wide` 计算精确的中心化整数点积。`--order i,j,...` 同时重排主投影的激活与权重，要求每处投影的 K 都与排列长度一致。残差分支仍按文件顺序。`--observed FILE` 逐项比较给定的输出。 |

成功时退出码为 0。检查发现风险、比较发现差异或运行结果不一致时返回 1。输入非法、图结构超出范围、I/O 错误和证明复核失败时返回 2。结果以 JSON 写到标准输出，处理失败时诊断信息写到标准错误。

`check`、`repair` 和 `verify` 可用 `--certificate FILE.lean` 保存新证书或核对已有证书。
CI 建议使用 **`--require-certificate FILE.lean`**，证书缺失时直接报错。
程序逐字节比较完整证书，只编译本地重新生成的证明。请勿直接执行来源不明的 Lean 文件。
证书注释中的 SHA-256 来自实际解析的同一份字节快照，指定实测记录时也涵盖输入行和输出文件。
任一 JSON 末尾添加换行，或仅修改 ONNX 元数据，即使 `compare` 通过，旧证书也会失配。
指定证书缺失或内容不符时返回 2。已复验的 `check` 反例仍返回 1。
修复方案不符或实测值有差异时返回 1，不为该候选生成通过证明。

## 支持的文件格式

JSON 中的权重按 **K 行 × N 个输出**排列。输出名称必须唯一，每个投影都直接读取图的外部输入。共享同一输入的投影必须使用相同的 K。名称须为非空可打印字符串。

```json
{"version":1,"sites":[{"name":"y","input":"x","zero":7,"weights":[[127],[7],[-5]]}]}
```

- 激活零点 `zero` 为 0 至 255 的整数，所有权重为 −128 至 127 的整数。K 范围为 1 至 16,384，N 为正数。权重零点固定为 0。
- 上例修复后，首项主权重变为 121，并新增 `"gather":[0]` 和 `"residual":[[6]]`。索引无重复且严格递增，所有输出列共用同一组残差行。无需修复时两个字段都省略。
- `run` 的输入按输入名给出非空 U8 行批次，例如 `{"x":[[255,255,0]]}`。实测输出以 `{"outputs":{"y":[[33267]]}}` 的格式提供，形状须一致，元素须为有符号 INT32。
- `repair`、`compare` 和 `verify` 的源文件只接受尚未拆分的投影。`check` 和 `run` 均可读取源文件和修复后的文件。

### 可选的 ONNX 适配器

集成测试使用 Python 3.13 和[固定版本的依赖](requirements-onnx.txt)。

```bash
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-onnx.txt
.venv/bin/python lean-audit repair examples/fanout.onnx "$out/fixed.onnx"
.venv/bin/python lean-audit observe "$out/fixed.onnx" examples/rows.json > "$out/cpu.json"
.venv/bin/python lean-audit verify examples/fanout.onnx "$out/fixed.onnx" \
  --rows examples/rows.json --observed "$out/cpu.json" --certificate "$out/Onnx.lean"
PYTHON="$PWD/.venv/bin/python" scripts/check.sh --onnx
```

对已有 ONNX 文件可执行 `repair original.onnx fixed.onnx`。适配器接受若干独立的二维 [MatMulInteger](https://onnx.ai/onnx/operators/onnx__MatMulInteger.html) 投影。输入类型为 U8，权重是内嵌的 S8 常量，输出类型为 INT32。批大小可以固定、使用符号或留空。激活零点可省略或提供一个 U8 标量。权重零点可省略，也可提供全零的标量或长度为 N 的向量。仅接受单一默认域，opset 从 13 到当前安装版本所支持的上限，IR 版本从 7 起。

修复结果保留单个投影，或先沿 K 轴执行 [Gather](https://onnx.ai/onnx/operators/onnx__Gather.html) 来计算残差投影，再按主投影、残差投影的顺序执行 [Add](https://onnx.ai/onnx/operators/onnx__Add.html)。读取时会检查两个分支的激活来源、零点、索引和形状。Gather 使用一维 INT32 或 INT64 索引。ONNX 到 ONNX 的修复保留输入输出接口顺序、类型、形状、IR 和 opset，重新生成内部名称和元数据。JSON 到 ONNX 默认使用 IR 9、opset 18，为每个输入分配动态批大小。

适配器会拒绝未使用的节点或常量、外部权重、可覆盖的初始化器、共享中间结果、训练图、自定义域及范围外的算子。对于更大的网络，需先提取独立投影。工具不会原地修改任意计算图。

## 证明覆盖范围

1. [Kernel](DeploymentAudit/Kernel.lean) 证明，对任意两个不同的权重位置要求 `−128 ≤ wᵢ + wⱼ ≤ 128`，是所有配对、所有 U8 激活下精确计算的充要条件。遇到违规配对，只需将这两个位置的激活设为 255，其余设为 0。[Evidence](DeploymentAudit/Evidence.lean) 证明该具体输入在 32 位累加和零点补偿后的误差。
2. 分别计算正权重和负权重绝对值的第二大值 `s`，保留重复值，缺少时补 0。把该方向的权重幅度限制到 `max(64, 128 − s)`。[Optimal](DeploymentAudit/Optimal.lean) 和 [Split](DeploymentAudit/Split.lean) 证明，其他安全方案若在一项多保留一些幅度，就必须在其他位置至少让出相同的幅度。每项残差的绝对值最多为 64。
3. 保留至少一列残差非零的全部行。[Mask](DeploymentAudit/Mask.lean) 证明在主权重已选定时，任何足够的共享掩码都必须保留这些行。[Certificate](DeploymentAudit/Certificate.lean) 证明主投影和残差投影可以独立打包，最终 32 位求和等于原始数学整数点积。
4. [Plan](DeploymentAudit/Plan.lean) 的 `verify_sound` 将每列数据和输入连线与源文件的规范化表示对应起来。报告的成本等于实际存储的残差绝对值之和，且对全部同形状、满足配对约束的主权重达到全局最小。不同最优主权重所需的行数可能不同。该目标不保证运行时间、内存占用或所有方案中的改动行数最小。
5. [Archive.equivalent](DeploymentAudit/Archive.lean)从解码后的 **K × N 矩阵**重建列和掩码，检查掩码中依次选中的位置与实际 Gather 索引完全一致，再对显式索引向量证明输出等价。例如 `[0,2]` 与 `[2,0]` 的成员掩码相同，[只有约定的顺序通过](tests/Examples.lean)。ONNX 证书还检查端口顺序、批大小、IR 与 opset。反例证书会将见证绑定到具体投影、物理分支、列号和零点，并核对各投影的风险列数和成本。

运算模型先把相邻两项的原始乘积之和限制到 [−32,768, 32,767]，单独处理奇数长度的最后一项，再加上 `−zero × Σ weights`。[Word](DeploymentAudit/Word.lean) 在给定的 K 上限下证明了累加前缀和补偿项的范围。定理要求完整的激活与权重对共同重排、Gather 连线正确、后端使用约定的运算。文件解析、哈希、后端选择、算子融合、机器码执行及后续浮点计算均在形式化证明之外。

## 本地验证及真实记录回放

```bash
scripts/check.sh
# 可选，指定本地已有的配套项目
python3 scripts/replay_quantization.py ../lean-quantization
```

离线测试把警告视作错误，审计证明依赖，运行 `leanchecker`，复核仓库里的三份证书，覆盖全部 65,536 种有符号字节对、小规模排列和 K = 16,384 的边界。可选的 ONNX 测试在 ONNX Runtime CPU 上分别关闭和开启优化执行修复后的模型，与独立 INT64 参考实现比较，并检验被篡改的图。直接将大量矩阵常量交给 Lean 内核归约的成本显著高于编译后的检查器，建议先对小规模投影生成证书。复核失败或内核检查超过 90 秒会返回错误。L5 结论限于该格式下成功重放的记录。文件来源、解析、从计算图提取操作数、摘要计算和真实设备执行仍需信任。实测相符仅覆盖所采集的输入行。

可选的[回放脚本](scripts/replay_quantization.py)按摘要从本地 [lean-quantization](https://github.com/shencebebetterme/lean-quantization) 仓库中读取三份数据。oneDNN 的预填充和解码两次记录中，饱和通道增量分别为 −16,696 和 21,613。在主投影的 24 种顺序下，修复后都与宽累加记录的 −17,018 和 26,046 一致。MLAS 回放则重建第 2,246 和第 2,247 项对第 62 列的影响，逐行匹配 2,002 条记录，其中 1,970 条发生变化。该脚本仅比较这些局部记录，不运行完整模型，也不依赖配套项目的构建。

## 审计打包后的 VNNI 投影

除了尾块计数，这组记录还单独测试了权重交换。五次 C 实测都与 ONNX Runtime CPU 对原始逻辑输入执行 `MatMulInteger` 的结果比较。

| 采集记录 | K | 交叉项计数 | C 输出 | ONNX CPU | 判定 |
| --- | ---: | ---: | ---: | ---: | --- |
| [填充尾块](examples/vnni.json) | 37 | 48 | 37,626 | 37,626 | 通过 |
| [四个完整块](examples/vnni-alt.json) | 64 | 64 | 906,176 | 906,176 | 通过 |
| [沿用逻辑长度](examples/vnni-bad-count.json) | 37 | 37 | 58,757 | 37,626 | 拒绝错误计数 |
| [互换两个打包权重](examples/vnni-swap.json) | 37 | 48 | 37,626 | 37,626 | 拒绝错误布局 |
| [互换后更改输入](examples/vnni-probe.json) | 37 | 48 | 7,791 | 906 | 拒绝错误布局 |

两类错误均由本地 C 测试程序主动注入。第四次运行中，物理位置 0 和 1 都读取 255，互换权重 127 和 100 后，所有寄存器快照、合并结果和最终标量都相同。只把逻辑输入的第 0 个字节从 255 改为 0，输出就相差 **6,885**。[联合 Lean 测试](tests/VNNI.lean.in)核对这些实测值，推翻交换后对所有输入都正确的结论，还证明计数修复后的记录与第一份实测逐字段相同。

### 离线复验

执行 `lake build` 后，使用单独的[记录检查器](scripts/vnni.py)。复验只需要 Python 3.10 以上版本、标准库和 Lean，无需 VNNI 处理器或 ONNX 依赖。

```sh
out=$(mktemp -d)
python3 -S scripts/vnni.py examples/vnni.json --write "$out/Good.lean"
python3 -S scripts/vnni.py examples/vnni.json --verify "$out/Good.lean"
python3 -S scripts/vnni.py examples/vnni-bad-count.json --write "$out/Bad.lean" || test "$?" = 1
python3 -S scripts/vnni.py examples/vnni-bad-count.json --verify "$out/Bad.lean" || test "$?" = 1
python3 -S tests/test_vnni.py Replay.test_five_captures_together
```

命令输出 JSON。通过时返回 0，已由内核证明拒绝时返回 1。`--write` 要求新路径。拒绝证书记录检查失败，布局和计算记录自洽时还证明具体差值，并检查假设修正计数后的记录。原始记录仍然失败。格式有误、读写异常、内核复验失败或超过 90 秒均返回 2。`--verify` 将完整证书与重新生成的源码逐字节比较，包括 JSON 原始字节的 SHA-256。过期证书返回 2 并报告 `certificate mismatch`。Lean 只以 `--trust=0` 编译本地重新生成的证明。

### 记录格式与保证范围

每份版本 1 的 JSON 包含一行 U8 激活 `x`、一列 S8 权重 `w`、两个标量零点 U8 `za` 和 S8 `zw`，以及 `0..K−1` 的排列 `order`。物理位置 `i` 读取逻辑位置 `order[i]`。`packedX` 和 `packedW` 分别按各自零点补齐到 `P = 16 × ceil(K / 16)`。该检查器接受 1 至 128 个逻辑位置，文件上限为 64 KiB，只接受整数数值，拒绝重复或多余的键。原有 `lean-audit` 图格式依旧要求权重零点为 0。

每次交替执行 `VPDPBUSD` 后，`seen.states` 都按偶数块、奇数块的顺序保存两个寄存器，各含四个 32 位整数。每个整数累加四个 U8 × S8 乘积。`seen.merged` 逐位置合并两个寄存器。检查器核对最终横向求和 `raw`、物理字节和 `sumX` 与 `sumW`、C 输出 `output` 和独立的 `onnx` 输出。规范记录要求 `crossK = P`。报告中的 `layout` 检查输入字节、顺序及计数范围，`replay` 比较记录值与物理模型。错误计数样例的这两项都为真，但未通过计数必须等于物理长度的结构检查。

探测样例中，交换权重后的输出为 7,791，ONNX 输出为 906，因此 `replay` 已经为假。仅凭这个判定无法发现寄存器中的第二处错误。采集脚本按打包后的字节逐项核对 C 读数，并按原始逻辑输入核对 ONNX 结果。[联合 Lean 测试](tests/VNNI.lean.in)从第一份实测记录重建整份探测记录。即使两个标量都不变，把尚未参与累加的寄存器读数 `seen.states[0][1][3]` 从 0 改成 42 也会被这两项检查分别拒绝。

```text
output = raw − za × sumW − zw × sumX + crossK × za × zw
output − Σᵢ (xᵢ − za)(wᵢ − zw) = (crossK − P) × za × zw
```

[Registers](DeploymentAudit/VNNI/Registers.lean)证明每个累加前缀在模 2³² 下的总和及八个 32 位值。每个寄存器只接收对应奇偶性的块，第 `j` 项累加块内偏移 `4 × j` 至 `4 × j + 3` 的四个乘积。测试中即使两个寄存器的改动恰好抵消、全部前缀合并结果都相同，检查器仍会拒绝。[Projection](DeploymentAudit/VNNI/Projection.lean)对任意联合排列、K 不超过 16,384、计数在 0 至 P 范围内的情形，证明上述有符号误差公式。[VNNI.sound](DeploymentAudit/VNNI.lean)同时证明采集行和任意合法 U8 输入行在该模型下使用实存权重时的结果。计数错误恰好在至少一个零点为 0 时不会改变输出。结构检查仍会拒绝这类记录。模型修复从实测输出扣除偏差，保留两份字节序列和全部寄存器快照。

### 可选的 CPU 复采

实测环境为支持 AVX-512F、VL 和 VNNI 的 x86-64 Linux，使用 GCC 11.5.0、GNU objdump 2.35.2、Python 3.13.2 和[固定版本的 ONNX 依赖](requirements-onnx.txt)。[采集脚本](scripts/capture_vnni.py)从反汇编中检查两个 XMM 点积目标寄存器和 32 位合并指令。输出目录须为空或尚未创建。

```sh
out=$(mktemp -d)
.venv/bin/python scripts/capture_vnni.py "$out/live" --sweep
PYTHON="$PWD/.venv/bin/python" scripts/check.sh --vnni
```

扫描将 2,048 次 C 执行与 ONNX Runtime CPU 对照，并用整数模拟器检查寄存器中记录的 73,728 个 32 位值。960 次错误计数中，600 次改变输出，360 次因零点取值而未显现。可选测试还启用 GCC 越界和未定义行为陷阱，执行 [65,536 次标量对照](tests/vnni_bounds.c)。五份归档记录可逐一在 Lean 内核中复验。其余扫描提供差分证据。有界 L5 保证依赖采集、解析和哈希准确，未证明编译器、处理器、运行时分派、任意其他内核或后续浮点运算的正确性。

## 引用

Ce Shen，[《Optimal Repairs for Saturating Byte Dot Products with lean-quantization and lean-quant-audit》](https://hexagonmath.org/2612.12388v1)，Hexagon，2026 年。

[PDF](https://hexagonmath.org/pdf/2612.12388v1) · [下载 BibTeX](https://hexagonmath.org/api/bibtex/2612.12388v1)

```bibtex
@misc{hexagon:2612.12388v1,
  title={{Optimal Repairs for Saturating Byte Dot Products
          with lean-quantization and lean-quant-audit}},
  author={{Ce Shen}},
  key={hexagon:2612.12388v1},
  howpublished={Hexagon preprint hexagon:2612.12388v1},
  year={2026},
  note={Contributor credit: Ce Shen. Text origin: Primarily AI-generated.
        All parts of this contribution have been checked and understood by a human.
        Declared AI tools: OpenAI generative AI tool (AI)},
  url={https://hexagonmath.org/2612.12388v1}
}
```
