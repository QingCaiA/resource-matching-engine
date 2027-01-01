# Independent holdout results · 独立盲测报告

**Resource Matching Engine v0.1.0** · PLANNER6-2 · 2027-01-02 (UTC+08:00) · Python 3.11.9 on Windows

| Set | Inputs | Matched and verified | Optimal | Infeasible | No verdict or mismatch |
|---|---:|---:|---:|---:|---:|
| [A · finite play](../tests/alpha/README.md) | 48 | 48 | 36 | 12 | 0 |
| [B · paired descriptions](../tests/beta/README.md) | 60 | 60 | 44 | 16 | 0 |
| First run A + B | 108 | 108 | 80 | 28 | 0 |
| [C · supplementary matrices](../tests/gamma/README.md) | 24 | 24 | 12 | 12 | 0 |

**What was blind?** The solver, verifier, routing files, limits policy and pre-existing examples were frozen before new examples were designed. Three separate AI sessions were each given the applicable input contract and asked to produce a deterministic generator with an exact reference algorithm. They were instructed to work in isolated folders without solver sources, earlier tests or results. The test coordinator had access to the engine and selected the coverage. This is an internal machine-run evaluation. The timestamps and hashes are local records, not third-party attestations.

**What counted as a pass?** The parent retained expected answers. A fresh interpreter received only the instance and ran the first call of a new session with default engine limits. A second interpreter rechecked service evidence against the input and reconstructed the initial packet without a base. Both had a 30-second watchdog per case. A pass required a verified matching verdict and either exact agreement on length and worst-case charge or a verified infeasibility certificate. A timeout, rejection or unsupported result would not count as a pass. The checker shares code with the solver. Expected answers come from separate enumeration programs.

## What was tested

- **A** enumerates small candidate tables and observation-contingent choices, including ambiguous observations, one-day cooldowns, rational weights and budgets. The oracle checks strict positivity using the union of feasible vertex supports.
- **B** gives 30 problems in two encodings each. The oracle enumerates task assignments, tables and policies. All 30 pairs agree on feasibility and the exact objective. The 60 input files are not 60 independent mathematical problems.
- The initial run exercised PLANNER6 on 100 inputs and SEM6+PLANNER6 on eight. It did not exercise the dedicated square-assignment code. **C was selected after the first run** to target that gap. The code stayed frozen. Four new matrices per order from 3 through 8 were tested. The oracle enumerates permutations. PAIR6 and PAIR6/RAW handled 12 cases each. Larger orders, long-run control and unrestricted problem families are outside these tests.
- The older 112-input development batch had 52 completed inputs on its first pass and 112 after feedback on the same cases. It is excluded from the holdout figures. The small periodic example is a smoke test only.

## Reproduction

~~~text
python -B -X utf8 tests/check_oracles.py
python -B -X utf8 tests/replay.py --output replay-output.json
python -B -X utf8 tests/matrix.py --output matrix-output.json
python -B -X utf8 tests/smoke.py
~~~

The reference generators run in temporary directories. The replay programs decline to overwrite a requested report. Compare case IDs, exact objectives, status and verification fields. Time and system details can differ. Once published, these are public regression cases. A future blind assessment needs new material.

| Stage | Evidence |
|---|---|
| Freeze | [Protocol and time](../freeze.json) · [214-file manifest](../ENGINE.sha256) |
| A and B | [Input and script hashes](../tests/panel-lock.json) · [First results](../tests/first-run.json) |
| C | [Supplementary lock](../tests/matrix-lock.json) · [First matrix results](../tests/matrix-first.json) |
| Controls | [Three successful answers, six tampered answers and a deliberate limit](../tests/smoke.py) |

## 中文说明

封存的 214 个文件包括 208 个 Python 文件、4 个来源摘要和两个原有示例。先固定求解与验收规则，再由只持有书面输入协议的独立 AI 会话出题。出题方与计算参考答案的程序没有调用被测引擎。协调方了解被测程序并选择测试方向。时间和摘要来自本地记录，未做第三方时间认证。

首轮 108 份输入全部通过，其中 80 份确认最优，28 份确认无解。A 组含多日决策、不可区分观察、冷却和有理权。B 组有 30 个问题，每个问题用显式选项和直接路径各表达一次，30 对结果全都一致。首轮实际调用两个分支，尚未触发方阵专法。首轮结束后保持代码不变，由另一会话新出 24 份方阵题，覆盖 3 至 8 阶，每阶四份。两条方阵路径各处理 12 份，合计 12 份最优、12 份有证无解。

每份输入单独启动一个进程求解，再启动另一个进程验原答卷、服务与传输包。每步时限 30 秒，目标值按精确分数比对。验证器与求解器共用部分代码，独立性来自另写的参考枚举算法。原研发批 112 个输入在收到反馈后才全部通过，不计入本次成绩。周期控制只做了示例检查。没有证明任意规模上的性能或正确性，也没有获得外部人工评审。复验公开测试集属于回归测试。
