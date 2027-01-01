# Resource Matching Engine

**v0.1.0 · Research preview · Python 3.11 · MIT**　|　[中文说明](README.zh-CN.md)　|　[Software DOI](https://doi.org/10.5281/zenodo.25873139)

Which complete plans should you keep before a failure is known? A row that is cheapest today can leave tomorrow's controller without a legal move. This engine searches finite resource allocation and matching problems for a small table of real plans. It checks exact totals, original prices, shared capacity and what a controller can observe. A second process can verify a proposed solution or an infeasibility certificate.

The first release packages the PLANNER6-2 integration. It runs offline using the Python standard library. Start with the [release ZIP](https://github.com/QingCaiA/resource-matching-engine/releases/tag/v0.1.0) or clone this repository. Run commands from the extracted root.

## A two-row decision

~~~text
python -B -X utf8 engine/engine_adapter.py engine/tiny.json --out reply.json
python -B -X utf8 engine/engine_adapter.py engine/tiny.json --verify reply.json
~~~

Expect an optimal result of **[2, "3"]** and a verified reply. On a clear day the cheapest plan costs 1. When it rains only the plan costing 3 is available. Both plans must be stored to preserve the two minimum prices. The controller cannot distinguish the states, so it must choose the second plan.

| Try next | What it demonstrates |
|---|---|
| [One slot](examples/one-slot.json) | Verified infeasibility under a smaller storage cap |
| [A periodic controller](engine/joint.json) | Four rows, guaranteed cost 6, limited memory and shared capacity |
| [Zero proof budget](examples/zero-proof-budget.json) | A resource limit, with no feasibility verdict |
| [Input guide](docs/guide.md) | The JSON contract, three CLI examples and serial sessions in Python |
| [Evaluation](docs/evaluation.md) | Frozen inputs, reference algorithms, first runs and limitations |

## Reading a result

For the basic finite model the objective is lexicographic. Minimize the number of stored rows first, then the worst-case execution cost. A price is an exact number such as "3" or "22/3". Keep the input, reply and limits together. Only accept an optimal or infeasible verdict after verification. The verifier checks the evidence against the supplied input and can be expensive.

| Status | Interpretation |
|---|---|
| optimal | A minimum-length table and a best guarantee at that length, within the specified model |
| infeasible | The evidence rules out every permitted length |
| limit, inconclusive | The computation did not establish a verdict |
| invalid, unsupported, rejected | Inspect the input, supported contract or submitted evidence |

## Reproduce the checks

~~~text
python -B -X utf8 tests/smoke.py
python -B -X utf8 tests/check_oracles.py
python -B -X utf8 tests/replay.py
python -B -X utf8 tests/matrix.py
~~~

The first holdout matched all 108 reference answers. This includes 30 pairs of equivalent inputs. A separate follow-up matched 24 new square-assignment cases. Both tests used the same frozen engine. They cover bounded families. They do not establish correctness for arbitrary inputs or test every controller mode. The test authors were isolated AI sessions working from written specifications. This release has no third-party human audit or end-to-end formal proof.

## Cite and reuse

QingCaiA. (2027). *Resource Matching Engine* (Version 0.1.0) [Computer software]. Zenodo. [10.5281/zenodo.25873139](https://doi.org/10.5281/zenodo.25873139)

For mathematical background see QingCaiA, [*Resource Allocation and Matching*, Volumes I–IV, 0.4.2](https://doi.org/10.5281/zenodo.25872577), especially Volumes II and III and the [cross-volume epilogue](https://github.com/QingCaiA/fault-tolerant-representatives/tree/2e2d2e5dab38fe54152e660772bc41c0dd55083a/Collected/v0.4.2). The book has its own verification package. Cite the software for computations and the book for the mathematical model.

[MIT licence](LICENSE) · [Citation metadata](CITATION.cff) · [Integrity manifest](SHA256SUMS). Keep all four snapshot files with the engine. Their hashes describe imported sources. The exact integrated files are identified by [ENGINE.sha256](ENGINE.sha256). AI systems assisted development, documentation and testing.
