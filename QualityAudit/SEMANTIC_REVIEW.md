# B01–B10 物理形式化语义复审（一次轻审）
**对象**：原始 B10 已验证完整归档 SHA-256 `8f444b76e3850eb162353264f0c01ab46a5d7c93f022eccbe15d550244bde06e`，273 个文件、197 个 Lean 模块（184 主项、13 独立勘误）；不是新批次。只读检查，没有修改 Lean 文件或发布 GitHub。此次云电脑已重置，没有固定 Lean 环境，因此不重新安装工具链，也不声称完成新的内核编译。上一次归档中已实际通过的 3020 项构建和严格验证记录原样保留。

## 总结
- 完整静态清单：197/197 文件与 CATALOG SHA-256、聚合 import 路径、归档验证记录一致。433 个顶层命名 theorem/lemma（含私有辅助定理），422 个直接 #print axioms 及对应归档输出；仅标准公理或无公理。
- 20 个跨批次重点样本检查了命题约束、单位、符号、非零分母、边界/退化情况和来源语义。它们不是随机样本，不能外推全库错误率。原始公式已按下表区分本轮直查和前次归档来源记录。
- 20 组独立算术/数学见证全部通过（部分是浮点近似，明确标记）；另有三个域外见证展示为什么物理假设不能省略。它们不是 Lean 复编译或实验证书。
- 没发现需要撤回的命题或正式证明错误。发现三类实际改进：七个公开辅助定理缺少直接公理输出（其中一个未在其他公理报告命题中看到使用），另有四个私有辅助定理；部分可复用数学定理的物理域比假设写出的狭义物理解释更小；将来源成立条件/充分性、单位和范围整理成结构化字段，并补独立见证。
- 已知 AAPT 两个来源勘误分别再核对原文（浮力变化、右手系叉乘符号）。官方解答本身的局部错误已经在库内明确区分，未重复计数。

本次方法参考 Anthropic 2026-12-23 [Tools for building a golden library for all of mathematics](https://www.anthropic.com/research/tools-for-a-golden-library)：把机器检查形式陈述与陈述自然语言含义分开，明确子句和约定，用小例子、边界反例和独立保留测试查出空真与错误泛化。我们没有运行其专用工具，也不引用其错误率来评价本库。

## 静态筛查
`STATIC_INVENTORY.csv` 每个模块一行，包含路径、源 SHA、声明计数、已归档的直接输出数、缺失的直接输出名、风险提示和原始来源链接。启发式扫描特征（可重叠）：除法173，sqrt30，log23，exp18，反三角3，rpow3，存在量词14，双条件33，下划线假设36，积分1，导数2。扫描命中**不等于错误**，尤其分母非零常由其他假设推出，下划线可能只是保留来源域。脚本不是 Lean 解析器；归档文件哈希及名称匹配是精确的，文本特征只是筛选线索。

## 优先行动：直接公理审计缺口（不是 Lean 错误）
| 模块 | 缺少直接打印的名字 | 实际源码使用关系 |
|---|---|---|
| AnjosFibonacciNetworkDuality | positive | 只见声明本身，未见名称在其他证明调用；不能推断已被已有公理打印覆盖。优先补单独打印。 |
| AlJaberStepwiseCapacitor | stored_formula | 两处在后续公式证明中使用，均有 principal audits；源码表明传递使用，但本次未重新计算内核依赖图。 |
| FaderoLITETiltMonotonic | positive_coefficient | width_tilt、tilt_decreases 均显式使用，两个主结论有直接报告。 |
| GaussianSparrowResolution | g_hasDeriv, g_deriv, g_second, pair_deriv | 导数链中显式使用，通向 stationary/midpoint_curvature/sparrow 的直接报告。 |
| PB2023Q20 | bounds5, sqrt2bounds, sqrt3bounds, bounds35 | 4 个 private 定理均在 answer 中显式引用，answer 有直接报告；不能从外部 import 假定可引用。 |

`ProposedExtraAxiomAudit.lean` 为未来运行的**未执行**外部审计文件，7 个 public helper 的完全限定名已核对。4 个 private helper 之后只能在隔离临时文件的命名空间内加打印再执行（不得无声修改历史归档）。虽然已归档的 principal audits 通常包含其传递依赖，只有实际 kernel 打印能确定完整依赖树。

## 重点样本复审（20项）
“直查”表示本轮重新取得原始论文/竞赛文本对应位置；“归档+逻辑”表示复核归档引文和 Lean 表达，不表示此次重新获取完整原文。每行见证编号对应实际运行的 SANITY_PROBES 日志。

| 模块/见证 | 来源核对 | 语义审查、发现或预期陷阱 |
|---|---|---|
| PB2025Q28Erratum / 01 | [直查官方 p2](https://www.aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=2) | 悬浮分数恒定不等于浮力恒定。正有效重力与质量使消去合法，实际源误仍成立。 |
| PB2025Q42Erratum / 02 | [直查官方 p3](https://www.aapt.org/Programs/PhysicsBowl/upload/PB25-Answers-solutions_v2.pdf#page=3) | 右手三维叉乘符号，电场方向结论需 B>0、能流+z；两者已明确。 |
| ThurowDepthOfField / 03 | [归档+逻辑](https://downloads.hindawi.com/journals/jamc/2009/198732.pdf) | 物距、对焦距离均>f；H=f²/(Nc) 不采用另加 f 的不同约定；远界分母 H−(g−f)>0，有限远界之外不宣称适用。对焦点模糊为0，两界恰好阈值。 |
| FaderoLITETiltMonotonic / 04 | [来源摘要确认；完整公式保留前次归档](https://pmc.ncbi.nlm.nih.gov/articles/PMC5940309/) | arcsin 有效域显式，等于1的端点可行。辅助定理缺直接打印见上；未排除的边界不是错误。 |
| BeattyYoungSymmetricSpringEffectiveMass / 05 | [归档+逻辑](https://pmc.ncbi.nlm.nih.gov/articles/PMC3413294/) | 实际积分而非假设积分结果，L>0；代数能量等式允许非正 m,M,A，物理上需非负质量、正面积及正伸长。频率比较明确 m,M,k>0；不是全非线性动力学解。 |
| JohalFiniteSystemWorkComparison / 06 | [直查 Table I、Eq4–9](https://arxiv.org/pdf/1601.07035) | 三种次序均匹配。若物理上称热效率，应要求 L<M<H、D>0；代数扩展可出现负功，CATALOG 原已明确这一点。非缺陷，但结构化写域更易复用。 |
| RyuGeneralizedEfficiencyOptimum / 07 | [归档+逻辑](https://arxiv.org/pdf/1810.11148) | Z、H、C、D 正且负载比>0，分母正，商极大唯一；D 是实际温差而非强制 H−C。D 可取非物理值使模型效率超1，不声称普遍物理效率界。须保留固定有效参数的近似约束。 |
| PB2024Q12 / 08 | [直查 exam p4](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-Draft-I-Final-version-2024.pdf#page=4) | 原题初速未显式给，现有文件注明理想从静止；应把答案标成该特定模型的结果而不是证明现实入水运动。时间域0≤δ≤T使平方比较成立。 |
| IdealSolarCellFillFactor / 09 | [直查 FF 定义，等效二极管模型归档](https://link.springer.com/content/pdf/10.1007/s40820-019-0287-8.pdf#page=8) | Jout 符号明确，Jsc、J0、a>0，功率端点为0、内部正，中间证明达到最大；FF<1 是归一化矩形面积界，不是实际转换效率。 |
| RTDQuadraticCalibration / 10 | [直查 Eq1–2，§3.1](https://www.mdpi.com/1424-8220/25/11/3374) | A,B 数值和单位匹配。A+2BT≥0选正确根；实用来源正温区，标准_range_branch 甚至对负T成立是代数扩展，不是负温区仪器校准。边界应记录为0–850°C。 |
| GABMoistureIsotherm / 11 | [直查 Eq16](https://www.mdpi.com/2304-8158/13/2/197) | Ka<1且Ka≥0、C>0确保极点不进入主定理。a=0合法且结果0；a≥0不自动意味着≤1，真实水活度应额外记录。Eq17另一处来源勘误已有专门模块，不另计。 |
| PassiveAcousticAbsorption / 12 | [直查 Eq8](https://www.mdpi.com/1996-1944/12/13/2099) | 正常入射、归一化实部 r≥0，反应项可任意符号，分母不会为0，完全吸收 iff 匹配。数学界与实际吸声装置性能区分。 |
| PB2022Q30 / 13 | [直查 exam p7](https://www.aapt.org/Programs/PhysicsBowl/upload/PB-Exam-2022.pdf#page=7) | 5 个正的位移长度，算术吻合；一般 average 定理未限制每段距离非负，若作为通用物理平均速率应补非负域；负和得到负数只是在数学域外，原题正数不受影响。 |
| CassieWenzelCosine / 14 | [直查 Eq2、4](https://www.mdpi.com/1996-1944/15/9/3112) | physical_cosines 明确 r≥1、c≤0、f∈[0,1]、rc≥−1；严格比较的更宽数学条件不自动保证余弦的有效区间。当前文字明确为模型，不实际判断润湿状态。 |
| WienRatioEmissivityBias / 15 | [直查 Eq5](https://www.mdpi.com/1424-8220/22/15/5722) | K 定义、等发射率无偏、K<0时偏差符号，与来源一致；分母正避免 totalized division。实际发射率≤1，Wien 波长温度范围、探测器校准属于来源经验约束，定理不提供实际测量保证。 |
| WLFShiftInverse / 16 | [归档+逻辑](https://www.mdpi.com/2504-4494/9/3/73) | log10不是 a；参考温度零点；极点 C2+d=0排除，inverse 也排除 C1+y=0。更一般数学 identity 不强制物理参数正是可复用而非漏洞。 |
| PhotoCompensationNonrect / 17 | [直查 Eq2](https://www.mdpi.com/1999-4907/9/3/109) | P 表示毛最大 Pn,max+R，非净最大；Eq2完全一致。给定非负判别式与根存在，推导为必要关系；没有证明任意物理参数都存在可接受补偿点，也未证明逆向。建议将 CATALOG “exact compensation” 改为“conditional necessary relation”。 |
| VFTGlassShift / 18 | [归档+部分本轮来源直查](https://www.mdpi.com/1996-1944/19/13/2814) | 自然对数参数；非零分母和 A≠0；余项是 exact rational residual，不含定量误差小的物理结论；应保留近似适用区说明，现有目录区分。 |
| PB2017Q46 / 19 | [B10原始归档](https://www.aapt.org/Programs/PhysicsBowl/upload/PhysicsBowl_2017.pdf#page=11) | 正半径、半径严格大小、两球同正电荷、总电荷守恒/等势近似；电子转移方向为电荷增多的相反方向。远隔独立电势模型明确，不是有限距离精确场解。 |
| BrixSugarSpecificGravity / 20 | [直查 Eq1–3](https://www.mdpi.com/2304-8158/14/16/2889) | 纯数学极点外正分母，与实际仪器 0–20°Brix 范围区分。正含量符号与逆算正确；不声称复杂样品的真实糖浓度。 |

没有重做所有来源的 full proof-source mapping；上述查验仅支持20项。无论通过或不通过，数值探针只能发现问题，不能取代 Lean 的正式证明或者物理专家的实验审查。

## 后续发布前轻检查清单
1. 每项记录原文具体页/式、引文链接、源术语与 Lean 变量一一对应、单位（特别 °C vs K、log10 vs ln、净 vs 毛能量）、符号约定、坐标系、归一化与近似前提。
2. 分开标记结论强度：identity / necessary implication / iff / existence / unique / bound。不要把必要式包装为存在充分证明。
3. 物理域记录成机器可读字段。检查非负性、非零分母、sqrt 非负被开方数、log 正参数、反三角条件、有效区间和源模型极点。Lean totalizes div/sqrt/log 等函数；域外值不是物理陈述。
4. 每个主定理至少一个满足假设的非退化示例；对严格不等式检查等号边界和域外反例。若存在/唯一是宣称的主结果，应从模型给出独立可行见证而不只在假设中写便利的结论。
5. 在隔离的测试文件中运行留存探针及直接打印所有命名辅助定理（可见性限制明确），重建整个项目。物理来源复审和 kernel 复审分别记录。
6. 检查目录宣传措辞与实际定理/假设一致；历史改动先登记，复审、构建、索引和远端 SHA 验证后才发布。严禁以此次静态轻审代替前次或将本库宣称为全球首次、物理规律实验认证。
