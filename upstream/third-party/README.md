# 源码来源

本项目保留各文件的版权行、许可和上游定理名，以及各 vendor 目录的许可证和来源清单。根目录的 NOTICE 是项目早期发布的历史版权公告，其进度说明有日期限制。

Tianyi 各目录中的来源记录保留了移植时的路径、补丁和哈希。比对早期记录时可查阅[改名前的移植源码](https://github.com/xliu2022/LPS1988Ramanujan-Lean/tree/cec2e5d73bc1f6a518634dac6dd72099b3604e24/IntervalsTuran/OriginalProof/Vendor)。本次发布的本地文件名和哈希见[源码清单](../SOURCE-MODULES.tsv)。

- Picard 概形和相关代数几何移植主要来自 [TianyiPeng/fermats-last-theorem](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a)，提交 `9e5f05a13048588eeef806e16f4cb2161801bc8a`。上游版权公告与许可证见同目录的 `fermats-last-theorem/NOTICE` 和 `LICENSE`。各 Lean 文件保留相应代码来源。
- QECert 相关移植来自 [QudeLeap/Lean-QECert](https://github.com/QudeLeap/Lean-QECert/tree/c0ff74952c65b48e2ba5430fc4dfa4459d120440)，各子目录保留具体导入和适配说明。
- mathlib 兼容模块的源码头部给出各自的原始版本。作为编译依赖的 mathlib 和其他 Lean 包的精确版本、Git 地址由根目录的 `lake-manifest.json` 锁定。
