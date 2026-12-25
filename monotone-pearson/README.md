# 压缩波形上的精确滑窗 Pearson 匹配

**重复命中要重复付费吗？** 允许把间距取得足够大时，[相同波形的任意多次放置](JOINT_SIGNALS.md)与单次的渐近最优代价一致。不同尺度的波形则能让共同代价逼近每种波形单独代价之和。Lean 验证了[多尺度内积界](JointBound.lean)和[多次放置的抵消恒等式](JointBinary.lean)。一个[有限构造](SPARSE_BOOK.md)只用 109 个模板段，同一文本可以实现任意间距至少为 12 的命中集合，ρ 约为 0.2530324。文本长度指数增长。归一化、布局和极限见书面证明。[按需读入](sparse_book.py) · [数值核验](JointReply.lean)

**同一条二值文本能装下任意判定串吗？** 可以，归一化比值 ρ 的渐近临界值是 **1/4**。[低于它](UNIVERSAL.md)，只换整数模板即可实现全部 2ᴺ 种答案，所有模板共用两个精确分数。固定内部阈值，且段数预算 k 和间隔倒数 G 都充分大时，若比值高出固定量，绝大多数长串连单独定制文本也无法实现。推广到非零阈值用书面证明。Lean 验证零阈值下的[通用构造](UniversalCommon.lean)、[任意文本上的困难串](UniversalWord.lean)和[万亿位参数](UniversalTrillion.lean)。代价在于[文本段数](STORAGE.md)必须指数增长。[构造程序](universal_words.py)

**存储指数在哪里发生变化？** 对 0<ρ<1/4，记 t=2√ρ。最优指数等于 1−H₂((1−t)/2) 当且仅当 t≥τ，H₂ 为二元熵。[唯一分界点](SWITCH.md)满足 **0.827<τ<0.842**，只需研究长度 3 至 6 的滤波器即可任意精度逼近。在分界点以下，[独立随机符号测试](UNIFORM-GAP.md)会严格高估最坏情形的得分。存储速率从正值趋近于零时，前者的归一化最优得分趋向 √(2/π)，后者趋向零。另有[从 ρ=1/5 开始的短证明](FIFTH.md)和[两系数问题的精确方程](TWO-TAP.md)。[计算上下界](bank_rate.py)

**小比值下能省多少？** [编码定理](RATE-GAME.md)给出任意正存储速率下最优对比度的有限逼近。[36 行滤波器构造](FILTER-BANKS.md)在 ρ=0.0001 时的渐近存储指数低于单脉冲构造的 **48.7%**。当 ρ 随 N 趋零且 Nρ/log N→∞ 时，[最优存储量的自然对数](MODERATE.md)渐近等于 Nρ/α。[二次型优化](SLOPE.md)和[对偶公式](BLOCK-DUAL.md)给出 α 的双侧逼近。[自适应分段](OSCILLATION.md)和[共享端点的估计](PHASE-BOUND.md)给出 **1.333725 < α ≤ 1.999**。在小比值极限下，最优指数与单脉冲指数之比严格介于 25% 和 37.5% 之间。这些结果描述增长率。Lean 已证明所列的有限引理，信息论、实分析和极限步骤采用书面证明。部分大表通过 Lean 执行和 Python 独立复算。

**能把曲线的最优倍率算准吗？** 对取值 0、1 的文本和正整数间隔 h，中心化内积差的平方最多为 kE · 16h³/(9h²−1)，其中 k ≥ 1 是模板的等差段数，E 是中心化模板能量。Lean 验证了[上界](SharpBound.lean)和[所有 h、k 的等号构造](SharpExact.lean)。[接近等号时，整条曲线也必须接近直线](SHARP_LAG.md)。[任意有限曲线](PROFILES.md)的渐近最优倍率可用有限个二次约束精确表示。三点时只需[四个二次式](three_scores.py)，[Lean 核验包络](ThreeEnvelope.lean)。[局部到全局](LOCALIZATION.md)的证明把这个结果推广到任意有限支撑信号，同一条文本可以隐藏它的不同平移。稳定性、归约及渐近极限见书面证明。

**一整条指定曲线能不能做出来？** 任意非常数整数曲线都可以用二值文本和分段常数模板精确复现，允许统一的偏移和正倍率。[按尺度累加的变化量](TRACES.md)给出模板段数、能量和可达倍率的双向常数界。Lean 已验证[任意等差段模板的下界](TraceNecessity.lean)和[有限整数构造](TraceFinite.lean)。对 N 点、q 个连续整数等级，最坏情况所需段数为 **Θ(min{N,log q})**。固定每窗中 1 的数量时，覆盖所有长度所需的最小常数段预算为 **1+⌈log₂ q⌉**，当 q 为二的幂时允许等差段也无法改进。[计数证明](CAPACITY.md)另附书面推导。[精确生成器](trace_synthesis.py)和[步长编码器](trace_capacity.py)均可直接使用。

**什么时候必须查遍所有位置？** 给定二值文本，只能按起点查询一个未知等差段模板的 Pearson 相关系数。令 ρ=2M/((1−θ²)kG²)，其中 M 是归一化窗口的最小离差平方和，k 是模板段数预算，全局间隔至少为 1/G。每个固定阈值下，目标比值低于 **0.4782312** 时，存在[同一文本上的一族模板](PEAKS.md)，即使只问有没有命中、每次都返回精确实数，也可能需要查遍全部 N 个位置。一个[有限实例](PeakFinite.lean)有 10¹⁸ 个起点，ρ 恰好为 0.4782。[较小的信号生成器](TRAINS.md)可以直接生成一万亿起点的压缩输入。两类孤立命中的渐近临界值都有收敛的有限优化刻画，当前共同上界为 **0.509**。整数证书与决策树已用 Lean 核对，归一化及极限论证另有书面证明。

**只查两端。** 当 ρ 以固定余量超过 **0.525** 且 k,G 充分大时，[十二次布尔查询](EDGES.md)即可决定有没有命中。若要输出全部 I 个命中区间，[扫描器](edge_search.py)至多查询 10I+12 个位置。实际调用使用有限输入判据。查询下界只针对按点查询相关系数的模型，允许直接读取模板时可以利用不同的算法。

**五次布尔查询，最坏情况下不能再少。** 二值文本、等差段模板及全局间隔承诺下，对至少七个起点给出一个新的[有限判据](BULK.md)。通过后，判定串只能是逐位交替、四周期单脉冲或其取反，或者除首尾以外全部相同。只用[至多五次布尔查询](bulk_search.py)即可恢复整串。同一条文本上，窗口长 402,686,738,432，九个起点恰好允许 16 种答案。[Lean 构造](BulkNine.lean)验证了 16 份模板的分段、相关判定和间隔。[自适应决策树下界](BulkOracle.lean)表明，若只能通过各窗口是否命中来了解模板，四次查询无法保证恢复全部判定。上界的局部排除证书由整数程序验证。

**重复判定的极限。** 任意长度为 q 的非恒定二进制词重复 m 次后，归一化方差边界与[固定有限问题](REPEATS.md)给出的极限相差至多 37q/m。对 [010 的重复](PERIODIC.md)，所有 m≥2、任意正段数比都有精确公式。比值大于 1 时，任何有限重复次数都达不到极限，误差为二阶。对 [0011 的周期片段](STABILIZATION.md)，保证所有起始相位都达到极限的最短长度恰为 5 或 7，取决于段数比。

**三窗的完整公式。** 对所有正段数比，二值文本打破周期二的极限恰有 19 段。只用 11 个简单循环就能精确重建整个函数，少一个都不行。把平均耗费和能量多项式相同的循环视为同一种，最小方案恰有 8 种。详见[完整证明和有限输入实例](CURVE.md)及[精确查询](three_curve.py)。改用直线表作统一上界时，绝对误差 0.01、0.001、0.0001 分别最少需要 [3、8、14 条直线](PRICES.md)。

**什么时候只查两个窗口就够？** 固定阈值 −1 < θ < 1 和段数比 κ > 0。二值文本归一化为 0、1，文本和模板分别至多有 ⌊κk⌋ 和 k 个等差段。模板和各窗口均非常量，各起点的相关系数与 θ 至少相差 1/G。令 M 为各窗口中心化平方和的最小值。对任意固定的、同时含有命中和未命中的连续判定串，当 k 和 G 独立趋于无穷时，可实现的 2M/((1−θ²)kG²) 的上确界趋于一个有限优化问题的值。段数比为 3/2 时，三窗判定偏离周期二的极限为 0.723511755 左右。至少有四个起点且判定违反周期二时，极限降到四次代数数 0.664841356566226… 。段数比从小到大变化时，最容易打破周期二的四窗模式依次是 0001、0110、0001、0011，三个切换点的代数次数为 4、4、8。参见[四窗切换定理与一般次数界](QUARTIC.md)。在有理段数比下，四窗以内的极限都能用根式表示。五窗首次出现[不能用根式表示的最优值](RADICALS.md)，覆盖包含 3/2 的一整段区间，伽罗瓦群是 S₈。在 3/2 处，至少五个起点且判定违反周期二时的极限约为 0.6457568095。在 29/20 和 153/100 处，五窗极限达到[代数次数上限 12](TWELVE.md)，伽罗瓦群是 S₁₂。两点各有一个邻域，按分数高度计数时，几乎所有有理段数比也达到该上限。有限输入的快速判据只需要向上取整的整数证书。满足全局间隔承诺且判据通过时，前两次相关比较就确定了所有起点的判定。对任意非恒定的三窗判定，任意正有理段数比对应的极限都是有理数或二次无理数。详见[代数公式与线性区间](ALGEBRAIC.md)、[任意固定判定序列](WORDS.md)、[三种精确渐近常数](TRIPLES.md)、[单调段的另一种证明](RIGIDITY.md)和[线性扫描](binary_cutoff.py)。

**没有全局间隔承诺时也能加速吗？** [混合差分扫描](LAG.md)直接求任意整系数等差段上的严格过阈值区间。在万亿样本、331 个起点的构造输入上，Python 单线程中位时间约为 5.26 毫秒，直接逐窗压缩点积为 241 毫秒。随机稠密输入只有五个起点时，直接计算更快。[原始计时](lag_timing.json)附带[复测程序](bench_lag.py)。

**搜索和输出的关系。** 在窗口方差有下界的条件下，[立方根搜索算法](CUBIC.md)用前缀卷积和两项校正缩小搜索代价。特定参数范围内，期望工作量与读取输入加最坏输出量只差对数因子。另见[固定窗口长度](FIXED.md)、[相邻切换的有限判据](CUTOFF.md)和[接近临界值时的输出数](STABILITY.md)。Lean 证明涵盖主要整数不等式及组合计数，实数归一化、极限推导和程序等价性仍需书面论证。

**二值文本的阈值过渡。** 两边各有 R 段、W≥RG、G≤R，间隔至少为 1/G。当 R、G 充分大时，零阈值下的最坏输出是 Θ(RG)，固定非零内部阈值下变成 **Θ(R G^(2/3))**。过渡发生在 |τ| 与 1/√G 同阶时。放宽到三个间距可选的取值即可恢复 Θ(RG)。下界构造中每个窗口的取值及重数都完全相同。详见[统一定理](BINARY.md)、[带符号求和](BinaryAlternation.lean)、[三次不等式](BinaryCubic.lean)和[构造与计数](BinaryMix.lean)。另有[三个具体大实例](BinaryExamples.lean)，其中一个二值文本在阈值 1/4096 下恰有 2,932,028,211,200 个孤立命中。

**只用几种幅值会少出多少结果？** 若文本只有 k+1 种取值，零阈值的五项紧界中可以把 H 换成 min{k,H}，允许取值间距任意大。若文本是绝对值至多 2^(B−1) 的整数，可以改用 min{B,H}。两个限制同时施加时取三者最小值。模板仍可使用任意实数幅值。对固定非零阈值，按实际占用的幅值尺度数也有紧界，二值文本的更强结论见上文。取值个数与其他参数同时增长时的紧性仍待证明。详见[定理、算法与证明范围](ALPHABET.md)、[整数单侧界](AlphabetUpper.lean)、[分段混合估计](AlphabetCost.lean)及[有限构造](SeparateLower.lean)。

[独立段数定理与完整推导](ASYMMETRIC.md) · [单侧上界](AsymmetricUpper.lean) · [五项下界](SeparateLower.lean)

**文本和模板分别限段。** 文本至多 r 段，模板至多 s 段，沿用下文的窗口长度、范数倍比与阈值间隔，则零阈值下最坏输出区间数为 **Θ(min{W, rs, rG², sHG², G√(rsH)})**，适用 r≥8、s≥9、W≥4、H≥1、G≥5。每个固定的内部阈值也有同阶结论，此时 r、s、G 要充分大，常数可依赖阈值。新上界 O(sHG²) 甚至只需模板分段单调，允许任意整数文本。单侧上界与零阈值的有限下界均从实际整数序列形式化，其他上界和非零阈值的参数校准仍含书面证明。

[编译版与两种 C++ 对照](NATIVE.md) · [二分搜索证明](CellSearch.lean) · [MATLAB 编译接口](stepIntervals.cpp)

**编译路径。** 整数阶跃信号可用独立的 C++17 和 MATLAB MEX 入口，精确比较正负有理阈值。12 组地震目录查询的一分钟刻度上，编译版核心中位数 30.25 微秒，已预处理文本的密集直方图对照 520.25 微秒。小时刻度上密集对照更快。常值段乘积、输入长度、幅值及阈值范围见[适用条件与全部数据](NATIVE.md)。

[局部周期与漂移](PERIOD.md) · [公开时间戳测量](CATALOG.md) · [固定阈值定理](POSITIVE.md) · [常值段加速及 MATLAB 复现](STEPS.md) · [Lean 主证书](CarrierCertificate.lean)

模板长 10¹⁸ 的合成例有 2⁴⁰ 个候选起点，输入合计 1,546 段。严格按 0.9999 阈值返回 65,536 个区间。运行 `python3 -B trillion.py --full` 或 `matlab -singleCompThread -batch "benchTrillion"` 可核对答案。后者还测量四条压缩计算路径。用 `benchTrillion(true)` 复跑含漂移的 768 区间变体。用 `benchCatalog` 测量 12 个基于公开事件目录的查询。

**只要求局部片段有共同周期。** 取模板跳变点及两端扫过的文本片段的共同周期 P≤(N−W)/2，找不到时令 P=N−W。设 Λₚ 计首周期内的有效跳变对。分段常值输入可用 (R+Λₚ+K)·poly(b) 位操作列出全部 K 个区间，b 为长度、样本及阈值参数的最大位数。无需窗口能量不变或阈值间隔。直接查询允许 −1≤τ≤1，负阈值也允许自动回退。

[联合最坏输出定理](JOINT.md) · [任意斜率搜索](BOX.md) · [变差界与紧例](VARIATION.md) · [受限增量搜索](DYADIC.md) · [输出界与下界族](MARGIN.md) · [可复核的实测](MEASUREMENTS.md) · [完整验证日志](verification.log)

**联合输出界。** 若窗口范数的最大倍比至多为 2^(H−1)，间隔至少为 1/G，模板长度为 W，文本长度可在 W 到 2W 中变化，总段数至多为 R，则最坏输出区间数为 **Θ(min{W,R²,RG²,RG√H})**。对任意固定的 −1<τ<1，G 足够大时，分段常值信号就能达到同阶下界，常数可以依赖 τ。零阈值可取 G≥5。条件和证据见[联合定理](JOINT.md)与 [Coherent.attain](CoherentSharp.lean)。

**给出分段等差整数波形，直接返回所有通过阈值的连续起点区间。** 自动模式支持升降、跳变和常量段，无需事先提供间隔。对于相邻增量在 3 至 5 的特殊输入，另有可证明的最优间隔指数。若 W≤N≤2W、每个窗口与阈值至少相距 γ，则在下述整数运算模型下，列出所有区间的期望时间为 Õ(R γ^(−1/6))。随机散列影响耗时，结果由整数证书或完整精算保证。

新入口 `box` 支持任意整数段。对 W≤N≤2W，在同样的间隔条件下，期望工作量有 Õ(R+min{rs,W,r/γ²,√(rsH)/γ}) 的理论界。H 衡量窗口去均值范数的倍比。固定倍比与不限振幅时，线性 R 界的间隔指数分别为 1 与 2，均有显式输出下界。任意 N≥W 还保留 Õ(R+r/γ²) 的界。计量模型和程序中实际采用的截断规则见 [BOX.md](BOX.md)。

两个输入各只增加 3、4 或 5，相关阈值固定在 0.9999。这样的信号仍能把两组布尔向量的**所有交集阈值判定**写进一条滑窗匹配结果。若文本与模板长度之比至多为二、每个窗口与阈值至少相距 γ，则答案所需区间数至多为 **O(R γ^(−1/6))**，其中 R 为输入总段数。保持线性 R 因子，1/6 不可再减小。

| 研究问题 | 结论与入口 |
|---|---|
| 如何处理任意跳变 | [对齐长段与包卷积](BOX.md)按能量分块，传播带误差上界的仿射函数。[下界](PulseRange.lean)可把窗口范数比控制在二以内 |
| 如何达到紧指数 | [分层卷积与自动模式](DYADIC.md)从粗到细估计四阶差分卷积，在能证实结果时停止。R=r+s，严格间隔下期望时间 Õ(R+min{rs,W,(rs/γ)^(1/4)}) |
| 如何精确计算 | [四阶差分卷积与整数判定](MONOTONE.md)适用于一般分段等差整数信号。对 r、s 段输入，单位代价整数模型下时间 O(rs(log(r+s)+log N))，空间 O(r+s+K)，K 是输出区间数 |
| 信号能表达什么 | [等重编码](INTERSECTION.md)支持交集大小、汉明球、布尔矩阵乘积、固定模板多数判定。包括按位投影、受限布尔电路下界与阈值电路上界 |
| 最坏要写出多少答案 | [间隔与 1/6 指数](MARGIN.md)给出与构造匹配的统一输出界。不要求间隔时，无条件存在 K=Ω(R²) 的例子 |
| 如何跳过不必要的精算 | [两套误差证书](SCREENING.md)在严格递增的特定斜率模型下计算两份列表，只在两份表一致时提前返回 |

## 试运行

Python 只需标准库。输入每一行给出 **样本个数、首样本值、每步增量**。段之间可以不连续。输出为闭区间，Python 起点从 0 开始，MATLAB 从 1 开始。常量窗口或常量模板判为不匹配。精确阈值请传有理数。

    python3 -B monotone_ov.py

[样例输入](monotone_ov.py)有三行红向量和三行蓝向量。信号展开分别有 5,119,744 和 5,105,920 个点，存储为 55 和 169 个段。命中的零基起点为 0、7,680、9,216、10,752、12,288。除以 1,536 后再对 3 取商和余数，即得到行对 (0,0)、(1,2)、(2,0)、(2,1)、(2,2)。

    from fractions import Fraction
    from ramp_match import matches
    from literal_pearson import side
    A, B = [[1,0],[0,1]], [[1,0],[0,1]]
    x, y = side(A,0,False,True), side(B,0,True,True)
    print(matches(x,y,Fraction(9999,10000)))
    # [(10240, 10240), (20480, 20480)]

MATLAB 在此目录中运行。需要 MATLAB 可用的 Python 环境。传入 int64，单条信号总长度也必须能用 int64 表示。内部使用 Python 大整数，未将严格判定转换为浮点数。

    x = int64(readmatrix('ov_text.csv'));
    y = int64(readmatrix('ov_pattern.csv'));
    p = int64(9999);
    q = int64(10000);
    hits = pwlPearsonMatches(x, y, p, q);
    assert(isequal(hits, int64(readmatrix('ov_starts.csv'))))
    [a, earlyA] = pwlPearsonMatches(x, y, p, q, int64(8));
    [b, earlyB] = pwlPearsonMatches(x, y, p, q, "events", int64([1 10000]));
    [c, cert] = pwlPearsonMatches(x, y, p, q, "auto");
    [d, proved] = pwlPearsonMatches(x, y, p, q, "dyadic", int64([1 1000]));
    assert(isequal(hits,a,b,c,d))

另可对任意整数波形使用 `pwlPearsonMatches(x,y,p,q,"box")`，或者添加第六个参数 `int64([1 4])` 仅尝试一次指定容差。Python 对应 `from box_grid import solve`，然后 `hits, certified = solve(text_runs, pattern_runs, limit=Fraction(1,2))`。当精度不足时两种接口都会精算。对小规模、极小间隔或已知高稀疏性的输入，请同时参考[负对照](MEASUREMENTS.md)。

四参数入口做完整精算。第五参数为 "auto" 时自动选择精度，两者都允许任意整数段。传整数块数或 "events" 要求相邻增量为 3、4 或 5，包括所有跨段位置。"chord"、"bucket"、"dyadic" 还要求 W≤N≤2W，最后的整数对为尝试使用的正有理容差。容差给得过大时仍能得到精确判定。第二返回值表示筛选或局部证书是否足够，直接调用完整求解器会返回 false。建议在新 MATLAB 会话中运行，避免 Python 模块缓存指向旧目录。

Python 的自动入口为 `from adaptive_grid import auto`，随后调用 `intervals,cert = auto(text_runs,pattern_runs,Fraction(97,100))`。

## 运行数据

[八组自动模式对照](MEASUREMENTS.md)同时计时两种 FFT 长度与完整压缩算法，列出有优势与落后的样本。以下为四参数求解器的独立实验。

[原始计时](pearson_timing.csv) · [脚本](benchPearson.m) · [MATLAB 核验](matlab_pearson.log)

第一组为 MATLAB R2026b 单计算线程、预热后五次交替运行的中位数。输入为合成三角波。模板 4 段，W=N/4，τ=0.37。两端均预先准备好所需的输入表示。稠密版使用循环 FFT 的有效位移和前缀能量，压缩版计入 MATLAB 到 Python 的调用。两者都要给出区间列表，计时前核对输出相等，并确认浮点基线离阈值足够远。

| 文本样本 N | 文本段数 | 稠密 FFT 毫秒 | 压缩精算毫秒 | 时间比 |
|---:|---:|---:|---:|---:|
| 16,384 | 4 | 0.454 | 1.249 | 0.36× |
| 131,072 | 4 | 3.880 | 1.438 | 2.70× |
| 1,048,576 | 4 | 29.683 | 1.405 | 21.13× |
| 1,048,576 | 16 | 33.674 | 1.541 | 21.85× |
| 1,048,576 | 64 | 31.733 | 2.047 | 15.50× |
| 1,048,576 | 128 | 31.798 | 3.585 | 8.87× |

若输入只有稠密数组，获得分段描述本身也需要读取数据。若分段来自有损拟合，精确性只针对拟合后的样本。这组测试不能说明在普通噪声波形上有相同加速。第二组约 2.46 亿点的测试在[筛选说明](SCREENING.md)中，以完整的压缩精算为基线，不能把两组加速比相乘。

## 复核与范围

在解压目录执行如下命令。Lean 4.19.0 只用 Std，Python 3.10 以上。环境变量 LEAN 与 MATLAB 可以分别指向可执行文件路径。

    sh verify_pearson.sh
    RUN_NATIVE=1 RUN_MATLAB=1 sh verify_pearson.sh

计时单独执行，不对机器相关的数字做相等断言。

    matlab -singleCompThread -batch "benchPearson; benchCertificate; benchEvents; benchGrid; benchAdaptive; benchBox; benchCatalog; benchTrillion(false); benchTrillion(true)"

[验证记录](verification.log)包括从空的模块目录编译 383 个模块、1230 项公理依赖检查、五十套基础 Python 对照和一套可选的原生实现对照。程序覆盖[密集逐窗核验与 OV](match_checks.json)、[等重投影](projection_checks.json)、[块误差](certified_checks.json)、[样条事件](events_checks.json)、[分层碰撞](grid_checks.json)、[自动模式](adaptive_checks.json)、[包卷积](box_checks.json)、[变差及插值](variation_checks.json)、[联合下界](joint_checks.json)、[固定正阈值](carrier_checks.json)、[独立段数](separate_checks.json)、[取值与尺度](alphabet_checks.json)、[二值阈值过渡](binary_checks.json)、[立方根搜索](cubic_checks.json)、[切换判据](cutoff_checks.json)、[稳定性](stability_checks.json)、[三窗极限](triple_checks.json)、[联合预算](word_checks.json)、[四窗序列](patterns_checks.json)、[搜索判据表](forcing_checks.json)、[独立上界审计](complete_checks.json)、[代数证书](algebraic_checks.json)、[四窗精确值](quartic_checks.json)、[三次切换](phases_checks.json)、[五窗与伽罗瓦群](five_checks.json)、[十二次紧界](twelve_checks.json)、[最小判据表](prices_checks.json)、[三窗完整分类](curve_checks.json)、[周期三精确公式](periodic_checks.json)、[周期四稳定长度](stabilization_checks.json)、[七窗排除](bulk_checks.json)、[九窗查询下界](bulk_family_checks.json)、[混合差分](lag_checks.json)、[阶跃算法](step_checks.json)、[大规模压缩实例](trillion_checks.json)、[二维整点与漂移](drift_checks.json)、[事件目录](catalog_checks.json)、[任意曲线](trace_synthesis_checks.json)、[段数容量](trace_capacity_checks.json)、[锐界](sharp_lag_checks.json)、[三点包络](three_scores_checks.json)、[通用文本](universal_checks.json)、[存储指数](storage_checks.json)、[稀疏命中词典](sparse_book_checks.json)、[滤波器与分界点](bank_checks.json)和[编译接口](native_checks.json)。单独选跑的 MATLAB 检查包括 1,200 组原生整数对照、84 组稠密相关对照、相等阈值、常量输入、万亿样本的单斜坡、单调编码实例和筛选回退。

**新结果的证明范围**见 [BOX.md](BOX.md#形式化边界)。[对齐和局部矩](BoxPackets.lean)、[路径到判定](BoxCertificate.lean)、[费用估计](BoxWork.lean) 与 [脉冲下界](PulseFamily.lean) 分开核验。全局分块及部分复杂度推导依赖书面证明。

**受限增量结果及通用整数内核的形式化入口**为 [Placed.reduction](OVSignal.lean)、[Placed.independent](IntersectionSignal.lean)、[Buffered.rawWithPadding](BufferedGate.lean)、[MarginFamily.family](MarginFamily.lean)、[积分矩重建](SparseReadout.lean)、[Screen.certified](Screen.lean) 与 [PieceSigns.jointRuns](PieceSigns.lean)。归约及判定使用精确的整数协方差不等式。[上界](MarginUpper.lean)、[同模型的下界](MarginSharp.lean)、[有间隔的判定](DyadicAlgorithm.lean)及[自动试算的正确性](Adaptive.lean)均有 Lean 总定理。外部复杂度结果、实数归一化、程序到形式模型的逐行等价与总运行时间推导仍依赖文献或书面论证。位复杂度另计。形式化核验不确立学术优先权。

归约中的相邻两类得分可能只相差约 W⁻³，使用双精度直接比较可能无法分开。决策问题在通用字 RAM 上的近二次时间下界仍以直接的低维双色正交向量假设为前提。无条件结果包括显式输出规模下界和基于已有多数函数定理的受限电路下界。
