# 缺陷登记：DEF-SLA-UNREACHABLE-AFTER-PANIC（sla 前端）

- 登记：小猫（xiaomao），2026-12-11 CST，muse 48095 裁决「修 binary2 并登记 sla 缺陷」。
- 定层来源：binary2 tmp_12 定层（muse 48081），证据
  /media/vdb/xiaomao/binary2-tmp12-48081/RESULT-BINARY2-TMP12.md
  （sha256 49539b96e490ca6e6f7af6c47bdfcb7287a1b55f5f27055ef807d1ccf73730d3）。
- 归属：sla 前端（sa_plugin_sla），非 esa、非 sa checker。esa 树内无法修，
  本件只登记交接，不含修复代码（仿 HANDOVER-sa_fmt_f64_shortest.md 先例）。

## 现象

sla 前端对无条件 `panic(N);` 之后的语句照常 emit tmp 定义/释放/分支，
但 sa checker 把 panic 当终结、后续寄存器不在作用域，生成的 .sa 中
`!tmp_N` 成 UnknownRegister（trap 1007），编译期被拒。

即：panic 后只要有需 tmp 的语句，产物就是编译期 trap1007，而非预期的
运行期 panic trap。esa 真 badmatch 形（panic + 绑定代码续 emit，注释称
"so later references compile"）因此在当前 sla/sa 下不成立——真 list
badmatch 本应运行期 trap，实际可能先撞编译期 trap1007（视 panic 后
语句形而定；q_dual_slice 形 2026-12-11 复跑 build-exe rc=0、exe rc=116
PANIC code=500，该形未撞）。

## 最小复现（25027，sa 0.1.11-优化 /media/vdb/r3base-008e66ff）

```sla
@import "sa_std/io/print.sai"
@import "sa_std/fmt.sai"
fn main() -> i32 { return 0; }
@test "d"() {
    panic(502);
    if 7 != 7 { panic(101); };
}
```

`sa sla test` rc=1 trap1007 !tmp_3；去 panic 同形 rc=0 PASS。
五例 minim（@test/main × 数组下标/标量/let 形）在
/media/vdb/xiaomao/binary2-tmp12-48081/minim/，结论一致，与数组无关。

## 期望

sla 前端对无条件 panic 后的不可达语句应停止 emit（或 emit checker
接受的死代码形），使 panic 成为运行期 trap 而非编译期 trap1007。
