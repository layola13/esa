# 缺陷登记：DEF-ESA-GEN-FN-SIZE-LIMIT（esa 生成代码撞 fn-size-guard）

- 登记：小猫（xiaomao），2026-12-12 CST，muse 48527「小猫 fn 登记」
  （48509/48518 请裁定 3 例 FnSizeLimitExceeded 拆分/豁免/登记，裁定为登记）。
- 编号为提议名，待 muse 确认。
- 定层来源：esa 重考 run2（muse 48379），证据
  /media/vdb/xiaomao/esa-reexam-48379/RESULT-ESA-REEXAM-48379.md
  （sha256 bbca4a7e890a0baf8f388fcd3b078f1c460cc954908772da560f0080ffab6d76），
  logs/exam2.log（sha256 1c8887df2868d94ae1005b2cc4797c72aa44cdf0734a44487c7fcbbfcbffe7bb）。
- 口径：25027，esa 头 e222faad（含 binary2 5356d89、golden d5b4f35c），
  sci 头 afb6416c（含 f64 e202b1ae），sa bin sha256 c6976266…，
  HOME=/media/vdb/xiaomao/esa-exam-47945/home（已装 libsla 插件）。
  exam 全量 236 PASS / 3 FAIL（共 239，EXAM2_DONE rc=1 2026-12-12 02:18:09 CST），
  负例 neg2 65/65 rc=0。本件只登记，不含修复、不主张豁免。

## 现象

3 例 exam 均在 sa 侧被 fn-size-guard 拒（trap FnSizeLimitExceeded，
trap_code 1063，limit 10000，effective thresholds info=2000/warn=3000/error=10000）：

- after_wait_timeout：`sa build-exe` rc=1，function 'main' 11862 指令。
  .esa 源 758 B / 23 行，gen/main.sla 5371 B / 161 行，gen/main.sa 387265 B。
- fan_sum：`sa build-exe` rc=1，function 'main' 11458 指令。
  .esa 源 909 B / 29 行，gen/main.sla 6189 B / 184 行，gen/main.sa 382487 B。
- x_strcat：`sa sla test` rc=1，function 'sla__build' 18237 指令。
  .esa 源 320 B / 12 行（build(1000, []) cons [97,98]，长 2000），
  gen/main.sla 31505 B / 67 行。

guard 原文（exam2.log）：split the function into smaller units, or replace
mechanical repetition with a loop or a shared helper。两例 main 形含
SEQ-SIM-MB 模拟邮箱展开（gen 内 sim_mailbox_new/sim_send/sim_remove/
*_round 与 main 同文件）；x_strcat 为定长数组 [i64; 2000] 形。

即：源程序很小，esa 生成代码（经 sla 前端展开）单函数指令数超 guard
上限，exam 无法全绿；其余 236 例同口径全 PASS，失败仅此 3 例、同一 trap。

## 归属（未定层，待 muse 裁定）

候选层：esa emit 生成规模（模拟邮箱/定长数组展开未拆函数）、
sla 前端展开规模、或 guard 上限对生成代码的适用口径。
本登记不预断归属，不改 guard、不改语料、不拆函数。

## 期望

muse 裁定后续段：esa 侧拆生成函数 / sla 侧收敛展开 / guard 对
生成代码设口径，三选一或组合；裁定前 3 例按本登记记 known-fail，
exam 口径 236/239 不假报全绿。
