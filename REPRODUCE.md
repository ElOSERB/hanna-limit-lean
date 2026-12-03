# Hanna 极限独立复验

资料日期为 2026-12-03。阅读报告请打开 Hanna-Audit-Report.pdf，完整的实跑记录见 Hanna-Full-Build.log。

## 从空目录复现

在 Linux x86_64 的空目录解压复验包，使用 Python 3.11 或更高版本、Bash、curl、GNU tar 与 zstd。构建需要访问 Lean、Mathlib 及各依赖的官方 GitHub 下载地址，保持数 GB 的空闲空间。执行

```bash
bash audit/reproduce.sh
```

脚本验证下载的 SHA-256，在本地安装指定 Lean 发行版，按 Mathlib 清单取得其依赖。它从源码重建与本题有关的全部 1,661 个依赖模块，随后从空目录按顺序编译 10 个原始模块、2 个独立新增的数学模块和 1 个审计模块。构建日志在 rerun/ 下。最后单独下载五个 OEIS 原文和数表，执行精确整数、有理数检查。数表比对使用审查当日固定的字节指纹。所有新生成的文件都位于解压目录，系统级 Lean 环境不需要调整。

## 文件与证明范围

- input/Hanna-limit-Lean.zip 是输入文件的原样副本。脚本解压后逐项校验。原包的 VERIFIED.txt 保留于输入存档，验证流程从不读取其内容作判断。
- audit/extra/HannaFormalExp.lean 给出形式指数的有限 Taylor 系数公式、微分恒等式与唯一性。
- audit/extra/HannaGenerating.lean 给出生成函数与递推的双向等价、解的存在唯一性和直接从生成函数出发的极限定理。
- audit/extra/HannaAudit.lean 遍历所有项目内核声明并检查公理，同时具体实例化五个 OEIS 参数。
- audit/build_deps.py 在单独的搜索路径下编译官方源码，不读取 Mathlib 的官方预编译缓存。Lean 自带 Init、Std、Lean、Lake 使用 Lean 4.19.0 官方发行物。
- evidence/ 含较新 OEIS 快照指纹、辅助检索记录及第一轮编译日志。开发阶段用过官方依赖缓存，最终编译的 LEAN_PATH 完全独立。
- SHA256SUMS 列出交付包中各文件的 SHA-256，可从解压目录运行 `sha256sum -c SHA256SUMS` 核对。
