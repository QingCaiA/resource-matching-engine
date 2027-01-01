# Input and evidence guide · 输入与核验指南

The preview works on **finite, explicitly specified contracts**. Start with [tiny.json](../engine/tiny.json). It uses a single observation for two possible bans. [joint.json](../engine/joint.json) is a separate periodic example with restricted memory. The book's unbounded mathematical models do not all have executors here.

## Walk through the smallest example

One row labelled 票甲 costs 1, weighs 3/2 and fails in rain (雨). The other, 票乙, costs 3 and weighs 2. In the absence of a ban the ledger needs mass 7/2 and minimum price 1. Rain leaves mass 2 and minimum price 3. Both rows are forced. The controller sees the same observation in the two states and must choose 票乙 for both. Thus the stored length is 2 and the guaranteed price is 3. The one-slot variant in [examples](../examples/one-slot.json) is infeasible.

最小例中，票甲价 1、权 3/2，雨天失效。票乙价 3、权 2，雨天仍有效。晴天必须保住原最低价 1，雨天必须保住原最低价 3。两张单都要存。调度者只收到同一个观察符号，必须始终选票乙，所以最短长度为 2，保证费为 3。总表上限改为 1 就无解。这个例子也说明，核账时的最低费用和执行时的保证费用是不同的量。

## A compact finite contract

The following schema describes the subset used in the fresh evaluation. JSON object keys must be unique. Use integers or fraction strings such as "3/2" instead of floating point. Use positive weights. Keep identifiers distinct and lists of names free of duplicates.

| Field | Meaning | 含义 |
|---|---|---|
| domain, blocks | For options, select one listed option per block. An option has ids, weight, cost and optional use, fail, cool, tasks lists. | 每块取一个完整选项，保留原编号。 |
| demands, arcs | An alternative path representation. A demand is a source and target pair. Each direct arc has src, dst, id, weight and cost. A channel consumes a shared resource. | 路径表达。直接弧的 channel 表示排他资源。 |
| bans | The declared failure alphabet. The JSON value null denotes the empty ban. | 故障名字表，null 表示空禁。 |
| H, B | H bounds distinct stored rows. Optional B bounds worst-case execution cost. | H 限制表长，B 可限制最坏执行费。 |
| limits | Each pair contains a nonempty list of zero-based block positions and a bound on distinct projected tuples. | 按位置投影去重后计数，位置从零起。 |
| eligible, pools | Each task lists eligible pools. Each pool has a capacity. Use two empty objects if there are no tasks. | 任务资格与池容量，无任务时各给空对象。 |
| rule.initial | Possible starting indices in the first layer. | 第一层可能的起始隐态下标。 |
| rule.layers | Lists of hidden nodes. Each node has obs, ban and edges. An edge has to, optional fee and optional exact fail or cool guards. The final target is 0 in these finite cases. | 逐层给出隐态、观察、禁名及出边。省略守卫和显式给空集不同。 |

For explicit options, weights multiply and prices add. Within a row, resource uses must be disjoint. The union of tasks of all retained rows must admit one common assignment. A repeated task counts once. For every original yesterday occupancy and the empty start, cross with every declared ban and the empty ban. A row is eligible if its cooldown names avoid yesterday and its failure names avoid the current ban. A single positive reweighting of the selected rows must reproduce all passing masses. Every nonempty column must also retain an original minimum-price winner.

At a given observation history the controller must act consistently over the remaining hidden histories. It pays the chosen row price and any edge surcharge. All permitted transitions matter. The finite objective used here is minimum length, then minimum worst-case total charge. This protocol explains the fresh cases. It is not a schema for every specialized backend.

显式行的权相乘、价相加。同一份方案内不能重复占用排他资源。所有留行共同使用的任务合并去重，须有同一份容量可行的派发。核账覆盖开局和所有原昨日占用，分别搭配空禁或单禁。留行只重赋一次正权，所有列须同时保量并保留原价赢家。同一观察历史下的隐态需要共同答复。有限期目标按表长、最坏累计执行费依次优化。

## Solver and verifier

Run the next commands from the repository root with Python 3.11. Keep the engine directory intact. Do not disable assertions. Use a fresh interpreter if another research snapshot has imported modules with the same names.

~~~text
python -B -X utf8 engine/engine_adapter.py engine/joint.json --out periodic.json
python -B -X utf8 engine/engine_adapter.py engine/joint.json --verify periodic.json
python -B -X utf8 engine/engine_adapter.py examples/one-slot.json --out negative.json
python -B -X utf8 engine/engine_adapter.py examples/one-slot.json --verify negative.json
python -B -X utf8 engine/engine_adapter.py engine/tiny.json --limits examples/zero-proof-budget.json
~~~

The first two pairs yield a verified [4,"6"] and a verified null, respectively. The last call deliberately exits with code 2 and status limit. A nonzero exit does not certify infeasibility. In a pipeline, verify the current output file only after a successful solve. Use the same limits on both sides.

前两组分别验证四行、保证费 6 和有证无解。最后一条故意把证明长度限额设为零，预期返回 limit 并退出 2。只有求解成功后才能对本次文件验收，避免误读上次留下的结果。

~~~python
from pathlib import Path
import sys
sys.path.insert(0, str(Path("engine").resolve()))
import engine_adapter as engine

session = engine.Session()
base = None
for path in ("engine/tiny.json", "engine/joint.json"):
    raw = engine.read(path)
    reply = session.run(raw)
    if "answer" not in reply:
        print(reply["status"], reply.get("reason"))
        continue
    answer = reply["answer"]
    proof = reply["attachments"]
    if not engine.verify_service(raw, answer, proof, reply["service"]):
        raise ValueError("service check failed")
    if not engine.receive(raw, answer, reply["packet"], base, service=reply["service"]):
        raise ValueError("packet check failed")
    print(engine.result(answer))
    base = proof
~~~

Use engine.run for a standalone request. Session is serial. Pass the previous successful full proof as base, initially None. A rejected, unsupported or incomplete call does not advance the base. A verifier may raise an exception. **Never accept a reported status alone.** The CLI uses complete evidence for its single-file verification form. The session API additionally supports receipt and reconstruction of packets. An independent reference oracle is supplied only for the small test panels.

## Scope and limits · 使用范围

- The adapter routes options, direct paths and supported matching, scheduling and mixed descriptions. The optional wrapper contains problem and request. Specialized modes include finite, period, repeat, mean and total under their own input and memory restrictions. Do not infer support for arbitrary station functions, unlimited memory or arbitrary infinite inputs.
- Use the included periodic example as a starting point for clock, memory and requested services. The new blind panel covers finite rules only. It does not estimate accuracy or runtime on periodic or large cases.
- Internal limits include joins, states, width, trials and steps. proof_bits constrains independently verifiable evidence. packet_bits bounds the transmitted representation. These are branch-specific accounting limits, not a process sandbox or a wall-clock deadline. Verify untrusted large inputs in an appropriately isolated environment and use external resource limits.
- 保留四个 snapshot 文件。它们标明导入时的来源摘要，并控制相应模块是否启用。集成版的 predict6.py 调整了导入时机，当前代码以根目录 ENGINE.sha256 为准。不同后端的计量字段和资源上限口径不同。应用层须单独设置时限与内存限制。
- 本次新题检验不覆盖无限系统、全部受限记忆模型或任意规模。软件没有端到端的 Lean 正确性证明。专著的随书证明单独归档，不能用其定理数量代表本软件已验证的范围。
