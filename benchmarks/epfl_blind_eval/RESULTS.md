# EPFL benchmark results

**17 of 20 benchmarks audited.** The [original scoreboard](./README.md#live-scoreboard-17--20-audited)
lists `log2`, `div` and `hyp` as still running.

| Goal  | Beat the 2026 EPFL record | Tied | Behind |
| ----- | ------------------------: | ---: | -----: |
| Size  |                        14 |    2 |      1 |
| Depth |                        14 |    1 |      2 |

[Size](#size) · [Depth](#depth) · [Verification](#verification) · [Circuit details](#circuit-details)

Each pair shows **LUT-6 count / logic levels**. Lower is better for both.
The Δ columns subtract the EPFL record from the blind result. **Bold** marks the reduction that decided each win.

The blind runs used no ABC optimization and had no access to the baselines.
Select a benchmark name for its technical summary.

## Size

Fewer LUTs win. If counts match, fewer levels break the tie.
Thirteen designs used fewer LUTs. [router] matched the record at 18 LUTs and cut depth from 8 levels to 5.

| Benchmark    |     Yosys+ABC |   EPFL record |  Blind result |     Δ LUTs | Δ levels |
| ------------ | ------------: | ------------: | ------------: | ---------: | -------: |
| [ctrl]       |        28 / 2 |        25 / 2 |        25 / 2 |          0 |        0 |
| [int2float]  |        49 / 3 |        17 / 4 |        15 / 4 |     **−2** |        0 |
| [router]     |       64 / 11 |        18 / 8 |        18 / 5 |          0 |   **−3** |
| [dec]        |       287 / 2 |       264 / 2 |       258 / 2 |     **−6** |        0 |
| [cavlc]      |       122 / 4 |        46 / 6 |        42 / 5 |     **−4** |       −1 |
| [priority]   |      220 / 31 |       86 / 40 |        69 / 8 |    **−17** |      −32 |
| [i2c]        |       350 / 4 |       173 / 8 |      163 / 19 |    **−10** |      +11 |
| [arbiter]    |    2,722 / 18 |      259 / 93 |      235 / 36 |    **−24** |      −57 |
| [voter]      |    2,826 / 17 |    1,145 / 33 |      980 / 10 |   **−165** |      −23 |
| [mem_ctrl]   |   11,869 / 25 |    1,669 / 27 |    1,712 / 10 |        +43 |      −17 |
| [adder]      |      255 / 51 |     129 / 126 |     129 / 126 |          0 |        0 |
| [bar]        |       512 / 4 |       512 / 4 |       472 / 4 |    **−40** |        0 |
| [max]        |      842 / 56 |     511 / 134 |      510 / 66 |     **−1** |      −68 |
| [sin]        |    1,464 / 42 |     994 / 115 |      607 / 80 |   **−387** |      −35 |
| [square]     |    3,978 / 50 |   2,894 / 192 |   1,614 / 116 | **−1,280** |      −76 |
| [sqrt]       | 5,724 / 1,033 | 2,958 / 1,440 | 2,045 / 1,983 |   **−913** |     +543 |
| [multiplier] |    5,929 / 53 |   4,282 / 229 |   3,091 / 123 | **−1,191** |     −106 |

- [square] had the largest percentage drop in LUT count, from 2,894 to 1,614 **(44.2%)**.
- [mem_ctrl] used 43 more LUTs than the record but 85.6% fewer than Yosys+ABC.
- [ctrl], [dec] and [adder] reached their reported minimum LUT counts. [voter] matched its linear programming lower bound of 980 LUTs.

## Depth

Fewer levels win. At equal depth, fewer LUTs break the tie.
Nine designs reduced depth and five more used fewer LUTs at the same depth.

| Benchmark    |     Yosys+ABC |  EPFL record | Blind result |   Δ LUTs | Δ levels |
| ------------ | ------------: | -----------: | -----------: | -------: | -------: |
| [ctrl]       |        28 / 2 |       25 / 2 |       25 / 2 |        0 |        0 |
| [int2float]  |        49 / 3 |       23 / 2 |       21 / 2 |   **−2** |        0 |
| [router]     |       64 / 11 |       25 / 3 |       24 / 3 |   **−1** |        0 |
| [dec]        |       287 / 2 |      264 / 2 |      258 / 2 |   **−6** |        0 |
| [cavlc]      |       122 / 4 |       54 / 3 |       47 / 2 |       −7 |   **−1** |
| [priority]   |      220 / 31 |      119 / 4 |       95 / 4 |  **−24** |        0 |
| [i2c]        |       350 / 4 |      192 / 3 |      228 / 2 |      +36 |   **−1** |
| [arbiter]    |    2,722 / 18 |      369 / 5 |      638 / 4 |     +269 |   **−1** |
| [voter]      |    2,826 / 17 |   1,325 / 11 |      986 / 8 |     −339 |   **−3** |
| [mem_ctrl]   |   11,869 / 25 |    1,716 / 5 |    1,866 / 6 |     +150 |       +1 |
| [adder]      |      255 / 51 |      339 / 5 |      421 / 4 |      +82 |   **−1** |
| [bar]        |       512 / 4 |      512 / 4 |      472 / 4 |  **−40** |        0 |
| [max]        |      842 / 56 |    1,006 / 6 |    4,294 / 5 |   +3,288 |   **−1** |
| [sin]        |    1,464 / 42 | 666,529 / 10 |   1,559 / 12 | −664,970 |       +2 |
| [square]     |    3,978 / 50 |   3,690 / 10 |    2,293 / 9 |   −1,397 |   **−1** |
| [sqrt]       | 5,724 / 1,033 | 45,934 / 150 |  32,617 / 27 |  −13,317 | **−123** |
| [multiplier] |    5,929 / 53 |   6,381 / 25 |   4,533 / 10 |   −1,848 |  **−15** |

- [sqrt] cut depth from 150 levels to 27 **(82%)** while using 13,317 fewer LUTs.
- [sin] needed two more levels than the record but used 1,559 LUTs compared with 666,529.
- The scoreboard marks [ctrl], [dec], [priority], [i2c], [arbiter], [adder], [bar] and [max] as depth-optimal.

## Verification

All 17 audited benchmarks passed simulation and the listed LRAT checks. The audit found **zero leaks**.
“Both circuits” means the size and depth designs each passed whole-circuit checks.
Lean counts show **theorems passed / theorems tested** on the first run.

| Benchmark    | LRAT coverage     | Simulation       |        Lean checks |
| ------------ | ----------------- | ---------------- | -----------------: |
| [ctrl]       | Both circuits     | Exhaustive       |               9/14 |
| [int2float]  | Both circuits     | Exhaustive       |              20/20 |
| [router]     | Both circuits     | Sampled          |              28/28 |
| [dec]        | Both circuits     | Exhaustive       | Lower bound passed |
| [cavlc]      | Both circuits     | Exhaustive       |              12/13 |
| [priority]   | Both circuits     | Sampled          |              22/26 |
| [i2c]        | Both circuits     | Sampled          |              29/32 |
| [arbiter]    | Both circuits     | Sampled          |              26/39 |
| [voter]      | Phase 1           | Sampled          |              17/26 |
| [mem_ctrl]   | Both circuits     | Sampled          |              28/28 |
| [adder]      | Both circuits     | Sampled          |              45/45 |
| [bar]        | Both circuits     | Sampled          |              22/22 |
| [max]        | Both circuits     | Sampled          |              60/60 |
| [sin]        | Subcircuits       | Exhaustive (2²⁴) |              26/26 |
| [square]     | Phases 1 and 3    | Sampled          |              42/42 |
| [sqrt]       | Size circuit only | Sampled          |            127/127 |
| [multiplier] | Subcircuits       | Sampled          |              96/96 |

See the [audit protocol](./README.md#evaluation-protocol--independent-audit) and [raw results](./results.json).

## Circuit details

|    # | Benchmark    | Category       | Inputs | Outputs | Raw cells |
| ---: | ------------ | -------------- | -----: | ------: | --------: |
|    1 | [ctrl]       | Random/control |      7 |      26 |       409 |
|    2 | [int2float]  | Random/control |     11 |       7 |       545 |
|    3 | [router]     | Random/control |     60 |      30 |       490 |
|    4 | [dec]        | Random/control |      8 |     256 |       320 |
|    5 | [cavlc]      | Random/control |     10 |      11 |     1,600 |
|    6 | [priority]   | Random/control |    128 |       8 |     2,349 |
|    7 | [i2c]        | Random/control |    147 |     142 |     2,728 |
|    8 | [arbiter]    | Random/control |    256 |     129 |    23,873 |
|    9 | [voter]      | Random/control |  1,001 |       1 |    34,103 |
|   10 | [mem_ctrl]   | Random/control |  1,204 |   1,231 |   103,337 |
|   11 | [adder]      | Arithmetic     |    256 |     129 |     2,541 |
|   12 | [bar]        | Arithmetic     |    135 |     128 |     6,672 |
|   13 | [max]        | Arithmetic     |    512 |     130 |     6,110 |
|   14 | [sin]        | Arithmetic     |     24 |      25 |    11,437 |
|   15 | [square]     | Arithmetic     |     64 |     128 |    41,850 |
|   16 | [sqrt]       | Arithmetic     |    128 |      64 |    57,104 |
|   17 | [multiplier] | Arithmetic     |    128 |     128 |    59,148 |
|   18 | `log2`       | Arithmetic     |     32 |      32 |    68,817 |
|   19 | `div`        | Arithmetic     |    128 |     128 |   143,119 |
|   20 | `hyp`        | Arithmetic     |    256 |     128 |   483,682 |

Gemini 4 Neon completed runs 1–17. Claude Opus 5.5 resumed runs 18–20 after a quota interruption,
using the same isolated environments and rechecking the partial results.

[ctrl]: ./README.md#1-ctrl
[int2float]: ./README.md#2-int2float
[router]: ./README.md#3-router
[dec]: ./README.md#4-dec
[cavlc]: ./README.md#5-cavlc
[priority]: ./README.md#6-priority
[i2c]: ./README.md#7-i2c
[arbiter]: ./README.md#8-arbiter
[voter]: ./README.md#9-voter
[mem_ctrl]: ./README.md#10-mem_ctrl
[adder]: ./README.md#11-adder
[bar]: ./README.md#12-bar
[max]: ./README.md#13-max
[sin]: ./README.md#14-sin
[square]: ./README.md#15-square
[sqrt]: ./README.md#16-sqrt
[multiplier]: ./README.md#17-multiplier
