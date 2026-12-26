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
