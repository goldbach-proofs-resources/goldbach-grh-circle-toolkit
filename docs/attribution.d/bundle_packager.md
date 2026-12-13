# Attribution Shard: `bundle_packager`

- **组件路径**：[`scripts/bundle_packager.py`](../../scripts/bundle_packager.py)、[`tests/test_bundle_packager.py`](../../tests/test_bundle_packager.py)、[`docs/tooling/MULTI_FILE_BUNDLE_GUIDE.md`](../tooling/MULTI_FILE_BUNDLE_GUIDE.md)
- **许可协议**：由 `@YiMing-N8S` 独立原创贡献，采用 [Apache-2.0](../../LICENSE) 许可。
- **来源说明**：对齐上游 `goldbach-proofs#8181` 与 `goldbach-web#26` 的离线多文件证明目录预检工具（`validate`），仅依赖 Python 3.10+ 标准库，严格校验 `lean/Conjectures/<C>/<L>.lean` 入口及同名目录 `lean/Conjectures/<C>/<L>/**/*.lean` 布局、单文件 `2 MiB` / 总计 `8 MiB` / `64` 文件上限、顶层纯 `import` 规则、包内无环可达 DAG 与 `<= 32` 外部社区依赖闭包。实际 `GBDL\x02` 打包与 `v=2` 上传票据提交由官方 `goldbach-web` CLI 执行。感谢 `@JasperHuwww` 在 PR `#308` 审阅中对 `#8181` 布局契约与职责边界的校准指正。
- **模型与工具**：`Model: Gemini 4 Carbon / harness: Antigravity`。
