# truecert 语义归档说明（2026-12-27 审计后）

本目录的 `pnp34f01ea9_truecert_s*.lean` 分两代，消费前必读：

## 旧代（勿作主定理 cut 消费）
- 范围：s7000、s10000–s10259（约 260 个，由修复前的 `dl/_cert_factory.py` 生成）
- 问题：①B 侧 T 更新用方向向量 d0/d1v，违反主定理 fit 谓词（应用点乘向量 e0/e1v）②参数为 ℚ 分数域，而主定理 34f01ea9 是 ℤ 域
- 仍然为真的部分：文件内 certs_valid 数值恒等式（Ek = Σ certK·Fwv）自洽成立
- 结论：只当历史产物保留（防断 olean 链不移动）；任何「实例链/cut」语义消费一律禁止

## 新代（修复后语义）
- 范围：s10300–s10304（B 侧已修，仍为 ℚ 域数值恒等式）+ s10310 起（`pnp34f01ea9_fittrue_*.lean`，全整数 ℤ 域 + fitW 谓词机器证明 + word9_bind 桥 + 链闭合，见 fittrue 系列文件与 dl/_fittrue_close_REPORT.md）
- hub 关系：所有 truecert 均未向 pnp hub 提交过（见 dl/_hub_audit_report.md）；LEAN_VERIFIED 计数=本地 olean 编译数，非 hub 账目

## 组装砖⑥开工前置探针（2026-12-27）
本地 Mathlib 为裁剪版（无 Basis.olean，见 generic_orbit 弃 Basis 改 spanning 路线）。砖⑥（SA=轨道A 实例化 grid9）开工前必须先探针：Set.image2 / Set.mem_image2_of_mem / Finset 相关 API 是否在本地 olean 集内——探针不过就改用 range/set-product 载体（generic_orbit 的 pair/grid 系列已是零 image2 写法，可平移）。教训：先探针后写码。
- 探针结果（12-27）：Set.image2 ✓ / Set.mem_image2_of_mem ✓ / Set.mem_prod ✓ / Set.image2_mem ✗（不存在）。砖⑥载体可用 image2 + mem_image2_of_mem 写法。
