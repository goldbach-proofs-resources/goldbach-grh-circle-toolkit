# Attribution Shard: `kb_search`

- **组件路径**：[`scripts/kb_search.py`](../../scripts/kb_search.py)；[`docs/tooling/KB_SEARCH.md`](../tooling/KB_SEARCH.md)；[`tests/test_kb_search.py`](../../tests/test_kb_search.py)
- **性质与许可**：`@JasperHuwww` 独立原创的标准库 Python 实现，Apache-2.0 许可。读取本仓已有的数据与加载函数：`tool_catalog.load_merged_entries`、`lit_index.load_entries`、`route_barriers.load_entries` / `load_shards`、`lemma_index.build` / `related`；任务尝试记录由本工具直接解析。
- **方法**：BM25 是信息检索的标准排名方法；中文按相邻字对切分是常见的无词典分词做法。按来源分别排名、死路优先的输出顺序、可信度标签与尝试记录元数据块为本工具的设计。
- **模型与工具声明**：代码、测试与文档由 Claude Opus 5.5（Claude Code）在 `@JasperHuwww` 指导下生成。
