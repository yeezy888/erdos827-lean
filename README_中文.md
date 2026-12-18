# 五点的十个外接圆半径

**叶梓、陶纬奇** · [中英文预印本](https://doi.org/10.5281/zenodo.25382661) · [English](README.md) · [软件 v1.0.0](https://github.com/yeezy888/erdos827-lean/releases/tag/v1.0.0)

[Erdős 第 827 题](https://www.erdosproblems.com/827) 的五点情形问，在无三点共线、无四点共圆的平面点集中，至少多少点能保证选出五点，使十个三角形的外接圆半径两两不同？称这样的五点组为彩虹集。一般平面的精确值仍未确定。

## 进展与验证范围

| 结论 | 数学论证 | 对应文件 |
| --- | --- | --- |
| 58 点足够，也得到抽象三元组着色定理 | 第 1 节与坐标证明 | [Lean 4 证明](Erdos827.lean) |
| 每 57 点至少有 9,417 个五点彩虹集。点数至少为 57 时，比例至少为 1/445 | 第 1 至 4 节，含六点引理最优界 | [算术检验](checks/arithmetic.py)、[六点消元](checks/sixpoint.py) |
| 凸位置下 22 点足够 | 第 5 节，九个有序顶点的两项检验 | [C++17 程序](checks/convex.cpp) |
| 一族十二点例子在参数充分小时，任意保持一般位置的添点都会产生彩虹集 | 第 6 节、附录 A | [极限情形](checks/local.py) |
| 七参数选择定理及二次式版本 | 附录 B | [整数消元](checks/seven.py) |
| 在四个三元组等值的附加条件下，两类十三点候选反例的参数落在一个真代数子集中 | 第 7 节、附录 C | [区间证书](checks/pasch.py) |

本仓库的 Lean 形式化只覆盖第一行。其他各行均须结合文稿的数学推导和独立程序阅读。附录 C 留有代数例外集，也没有覆盖所有十三点构型。

[Martínez 与 Roldán-Pensado 的预印本](https://arxiv.org/pdf/1402.6276) 陈述了上界 37。[Chambers](https://github.com/chambersmason/erdos827-n5-le-64/blob/main/REPORT.md) 指出了该预印本第 3 节的计数问题，并给出上界 64 的形式化证明。一对共边的等半径三角形只用四个点，能出现在许多五点组中。本文控制了这类重复，将该路线的上界推进至 58 和 57。37 是否足够仍无法由此判定。[矩形双曲线上的精确值 13](https://github.com/Atreides-coder/erdos827-hyperbola) 给出一般平面的已知下界。

## 复核 Lean

工具链为 Lean 4.31.0，mathlib v4.31.0。安装 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。首次配置需要联网下载依赖。

```sh
lake exe cache get
bash check.sh
```

若已有版本匹配的 mathlib 环境，且已设置好 `lean`、`leanchecker` 和 `LEAN_PATH`，可直接运行 `PREPARED_LEAN=1 bash check.sh`。脚本用一个 Lean 工作线程，以 `--trust=0` 编译，检查两条主定理的公理依赖，再用 Lean 自带的 `leanchecker` 重放项目模块。重放时会加载已导入的依赖。

- `Erdos827.rainbow58` 证明三元组着色定理，条件为含任一固定点对的三元组中，每种颜色至多出现两次。
- `Erdos827.Plane.plane58` 直接处理实坐标平面上的有限点集，包含外接圆的存在性与唯一性。`On` 中的 `r` 表示半径平方。

两条定理的公理依赖均只有 `propext`、`Classical.choice`、`Quot.sound`，见 [Lean 日志](logs/lean.log)。

## 复算其他结果

需要 Python 3.10 以上版本和支持 C++17 的编译器。请保留断言。程序只用标准库，输入均由代码生成。以下命令依次执行各项完整检验。

```sh
mkdir -p build
python3 checks/arithmetic.py
python3 checks/sixpoint.py
c++ -std=c++17 -O3 checks/convex.cpp -o build/convex
./build/convex
python3 checks/local.py
python3 checks/seven.py
python3 checks/pasch.py
```

- [六点检验](logs/sixpoint.log) 的两类分支数为 23,031 和 22,607。共 45,638 个分支均须导出矛盾，达到搜索限额不能算作排除。
- [凸位置检验](logs/convex.log) 最后两轮分别测试 11,872 和 5,701 个候选，均无剩余。
- [算术及附录 A、B](logs/arithmetic-local-seven.log) 包括 5,940 组局部不等式、三类极限和 3,012 个七参数模式。
- [附录 C](logs/pasch.log) 在一组特化参数处验证了 1,458 个首项系数不为零和 19,683 对多项式互素。由此推到一般参数的论证见正文。

有限复算采用 Linux、CPython 3.10.12 和 GCC 11.4。可在 Linux 用 `sha256sum -c SHA256SUMS`，或在 macOS 用 `shasum -a 256 -c SHA256SUMS` 检验文件完整性。

## 致谢、AI 使用与许可

感谢 Erdős Problems 论坛的贡献者和 Lean、mathlib 开发者。文稿注明了 Martínez 与 Roldán-Pensado、Chambers、sallerk、Kiichi、evstki 和 Atreides-coder 的相关工作。

本研究广泛使用 OpenAI Codex（GPT-6）探索构型、提出与审查数学论证、生成 Lean 证明和计算程序、执行检验、绘图、撰写及翻译。机器核验的范围见上表。

本仓库代码及说明采用 [MIT 许可](LICENSE)，Zenodo 双语预印本采用 CC BY 4.0 许可。引用信息见 [CITATION.cff](CITATION.cff)。
