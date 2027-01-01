# 资源分配与匹配通用引擎

**v0.1.0 研究预览版 · Python 3.11 · MIT**　[English](README.md)　[软件 DOI](https://doi.org/10.5281/zenodo.25873139)

故障还没发生，应该先存下哪几份完整方案？引擎从真实方案中寻找一张尽量短的表，同时考虑原始总量、最低费用、共同容量以及调度者能看到的信息。在本版的基本有限期模型中，先求最少行数，再求该长度下的最低最坏执行费。求解后，可以在另一个进程用原输入核验证据。

本版基于 PLANNER6-2。解压后在根目录运行，使用 Python 标准库，无需联网、安装求解器或连接研究数据库。

## 先试一张两行表

~~~text
python -B -X utf8 engine/engine_adapter.py engine/tiny.json --out reply.json
python -B -X utf8 engine/engine_adapter.py engine/tiny.json --verify reply.json
~~~

预期结果为 **[2, "3"]**，随后看到 verified。票甲晴天只花 1，雨天失效。票乙一直能用，花费 3。要让晴雨两种情形都保留原最低价，两张票都得存。调度者看不出晴雨，只能选票乙，所以保证费是 3。

| 输入 | 应看到的结果 |
|---|---|
| [表限一行](examples/one-slot.json) | infeasible，附带排除所有允许长度的证据 |
| [周期控制器](engine/joint.json) | 表长 4、保证费 6，涉及受限记忆、共同容量与身份约束 |
| [证明长度限额为零](examples/zero-proof-budget.json) | 配合 tiny.json 使用，状态为 limit，不能据此断定无解 |

[输入与核验指南](docs/guide.md)给出三种调用、字段含义和 Python 会话示例。费用与质量使用整数或精确分数字符串。仅在验证通过后采信 optimal 或 infeasible。limit、inconclusive 表示未给出结论，invalid、unsupported、rejected 分别提示检查输入、支持范围或证据。

## 复现实验

~~~text
python -B -X utf8 tests/smoke.py
python -B -X utf8 tests/check_oracles.py
python -B -X utf8 tests/replay.py
python -B -X utf8 tests/matrix.py
~~~

第一轮 108 份新输入均与独立参考答案一致，包含 30 对等价表达。随后另出 24 份方阵新题，全部通过，两组成绩分列。题目由只看书面协议的独立 AI 会话生成，发布后可作为回归集使用。未经过第三方人工审计，也未对整个引擎做端到端形式化。有限样例不代表所有规模、周期或记忆协议。

[盲测报告与适用范围](docs/evaluation.md) · [首轮原始结果](tests/first-run.json) · [方阵补测结果](tests/matrix-first.json)

## 引用

软件请引 QingCaiA. (2027). *Resource Matching Engine* (Version 0.1.0). Zenodo. [10.5281/zenodo.25873139](https://doi.org/10.5281/zenodo.25873139)。

数学背景请引[《资源分配与匹配》第一至第四卷 0.4.2](https://doi.org/10.5281/zenodo.25872577)。卷二讨论整份预案和局部容量，卷三讨论信息与策略，[跨卷终章](https://github.com/QingCaiA/fault-tolerant-representatives/tree/2e2d2e5dab38fe54152e660772bc41c0dd55083a/Collected/v0.4.2)讨论同表执行。专著另有独立随书程序。引擎只实现文档限定的计算协议。

[MIT 许可证](LICENSE) · [引用元数据](CITATION.cff) · [校验清单](SHA256SUMS)。请保留四份 snapshot 文件，集成版逐文件校验以 [ENGINE.sha256](ENGINE.sha256) 为准。人工智能系统参与了开发、编写和测试。
