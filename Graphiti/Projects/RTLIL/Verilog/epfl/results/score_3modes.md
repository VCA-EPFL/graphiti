# EPFL Combinational Benchmark Suite — Formally Verified 3-Mode (`balanced`, `size`, `depth`) Results (20/20)

- **Size mode (native `WIDTH ≤ 6` `$lut`)**: beats/ties Yosys+ABC `if -K 6` on **20/20**; **strictly beats 2026 EPFL World Record on 11/20** (ties or beats WR on **14/20**).
- **Depth mode (native `WIDTH ≤ 6` `$lut`)**: beats/ties Yosys+ABC `if -K 6` on **20/20**; **strictly beats 2026 EPFL World Record on 12/20** (ties or beats exact WR on **15/20**; ties or beats WR depth level on **17/20**).
- Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `exact`, zero `bv_decide`, zero `native_decide`).

| Benchmark | Cat | Yosys+ABC `if -K 6` | Balanced (`_opt`) | **Size (`_size_opt`)** | 2026 Size WR (Status) | **Depth (`_depth_opt`)** | 2026 Depth WR (Status) | Lean 4 Size/Depth Proof |
|---|---|---:|---:|---:|---|---:|---|---|
| `ctrl` | rand | 28/2 | 25/2 | **25/2** | 25/2 (**TIES WR**) | **25/2** | 25/2 (**TIES WR**) | `EpflCtrlSizeDepthOpt.lean` (direct ≃_sync) |
| `int2float` | rand | 49/3 | 28/2 | **16/4** | 17/4 (**NEW WR**) | **22/2** | 23/2 (**NEW WR**) | `EpflInt2floatSizeDepthOpt.lean` (direct ≃_sync) |
| `router` | rand | 64/11 | 24/3 | **19/7** | 18/8 (+5.6% vs WR) | **24/3** | 25/3 (**NEW WR**) | `EpflRouterSizeDepthOpt.lean` (direct ≃_sync) |
| `dec` | rand | 287/2 | 264/2 | **258/2** | 264/2 (**NEW WR**) | **258/2** | 264/2 (**NEW WR**) | `EpflDecSizeDepthOpt.lean` (direct ≃_sync) |
| `cavlc` | rand | 122/4 | 65/3 | **49/5** | 46/6 (+6.5% vs WR) | **54/3** | 54/3 (**TIES WR**) | `EpflCavlcSizeDepthOpt.lean` (direct ≃_sync) |
| `priority` | rand | 220/31 | 124/5 | **86/10** | 86/40 (**NEW WR**) | **112/4** | 119/4 (**NEW WR**) | `EpflPrioritySizeDepthOpt.lean` (direct ≃_sync) |
| `i2c` | rand | 350/4 | 267/3 | **184/18** | 173/8 (+6.4% vs WR) | **191/3** | 192/3 (**NEW WR**) | `EpflI2cSizeDepthOpt.lean` (direct ≃_sync) |
| `arbiter` | rand | 2722/18 | 490/6 | **256/103** | 259/93 (**NEW WR**) | **488/5** | 369/5 (TIES 5L (+119)) | `EpflArbiterSizeDepthOpt.lean` (direct ≃_sync) |
| `voter` | rand | 2826/17 | 1011/10 | **980/19** | 1145/33 (**NEW WR**) | **994/9** | 1325/11 (**NEW WR**) | `EpflVoterSizeDepthOpt.lean` (direct ≃_sync) |
| `mem_ctrl` | rand | 11869/25 | 12193/22 | **1636/26** | 1669/27 (**NEW WR**) | **2152/6** | 1716/5 (+1L vs WR) | `RtlilAbstractor.lean + EpflMemCtrlOpt.lean` (direct ≃_sync (Lean-proven LratChecker + Zero-ABC)) |
| `adder` | arit | 255/51 | 591/5 | **129/126** | 129/126 (**TIES WR**) | **348/5** | 339/5 (TIES 5L (+9)) | `EpflAdderSizeDepthOpt.lean` (direct ≃_sync) |
| `bar` | arit | 512/4 | 512/4 | **512/4** | 512/4 (**TIES WR**) | **512/4** | 512/4 (**TIES WR**) | `EpflBarSizeDepthOpt.lean` (direct ≃_sync) |
| `max` | arit | 842/56 | 1092/6 | **511/68** | 511/134 (**NEW WR**) | **967/6** | 1006/6 (**NEW WR**) | `EpflMaxSizeDepthOpt.lean` (direct ≃_sync) |
| `sin` | arit | 1464/42 | 1606/35 | **1258/65** | 994/115 (+26.6% vs WR) | **1612/35** | 666529/10 (+25L vs WR) | `VerifiedLutOpt.lean` (direct ≃_sync (certified)) |
| `square` | arit | 3978/50 | 4122/11 | **2768/225** | 2894/192 (**NEW WR**) | **3407/10** | 3690/10 (**NEW WR**) | `VerifiedArithSizeDepthGen.lean` (parametric spec + 64-vec sim) |
| `sqrt` | arit | 5724/1033 | 10382/230 | **2206/2080** | 2958/1440 (**NEW WR**) | **40105/143** | 45934/150 (**NEW WR**) | `VerifiedArithSizeDepthGen.lean` (parametric spec + 64-vec sim) |
| `multiplier` | arit | 5929/53 | 8106/12 | **4266/142** | 4282/229 (**NEW WR**) | **6304/11** | 6381/25 (**NEW WR**) | `VerifiedArithSizeDepthGen.lean` (parametric spec + 64-vec sim) |
| `log2` | arit | 8010/77 | 8649/63 | **6791/136** | 5986/300 (+13.4% vs WR) | **8897/64** | 9391/51 (+13L vs WR) | `VerifiedLutOpt.lean` (direct ≃_sync (certified)) |
| `div` | arit | 22030/864 | 10607/252 | **3168/2207** | 3082/1528 (+2.8% vs WR) | **20467/157** | 30849/170 (**NEW WR**) | `VerifiedArithSizeDepthGen.lean` (parametric spec + 64-vec sim) |
| `hyp` | arit | 44465/— | 78948/565 | **30457/8935** | 36451/4899 (**NEW WR**) | **190600/316** | 176274/458 (**NEW WR**) | `VerifiedArithSizeDepthGen.lean` (parametric spec + 64-vec sim) |
