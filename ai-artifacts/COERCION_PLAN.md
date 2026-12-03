# Isabelle 的 coercion 系统：设计文档

状态（2026-12-02 19:18 UTC）：阶段 0a 的原型有参考版本和快版本，带断言测试与变异检查；两个版本在全部测试上结果相同，第 9 节的每一格都已实测。快版本的代码经过评审（第 6 轮），意见已改完。阶段 0b（deferred node）在两个版本上都已做出，带测试与变异检查；它的代码评审（第 7 轮）没有通过，裁定的改动已全部做完并经会话重跑全部测试核实（13.3）。针对小尺寸的求解方式（小的 batch 先按扫描的方式解）已在正式文件里，带交接的测试；扫描本身又按分阶段计时改省了几处，界限按实测重定（第 2 节第 18 条，数据在 13.4：N = 1 到 10 时中位倍数从 6 到 9 倍降到约 3 到 4 倍）。进补丁之前的开销条件（闸门 2：整个检查对原版；T14 (a)：操作计数不随长度增长）都已通过；闸门 1 改成按语料加权、census 之后判定，「引擎对普通类型推断」的倍数只记录（第 1 节第 11 条、第 2 节第 10 条）。feature 仓库有本地提交，还没有推送，也还没有在 MLML 里登记。
本文档只写当前的设计、作者的决定、待定事项。讨论与评审的文件列在第 16 节。

本质：新引擎不再边读边决定在哪里插 coercion。
它把一批 term 里所有的类型等式和「这个类型要能转成那个类型」的约束先收齐，再按一条固定规则一起解。
所以结果不依赖书写先后，写出来的类型一定算数，没有唯一答案时报错而不是悄悄挑一个。

## 0. 术语

本节是权威。技术名词一律用英文原词。

- **coercion**：用 attribute `coercion` 登记、由类型推断自动插入的函数。
- **原版**：Isabelle2026 的 coercion 推断，在 `src/Tools/subtyping.ML`。它有两个算法：
  - **原版第一算法**：每个 term 走一遍，在第一次类型冲突处当场插 coercion（`coercion_infer_types`）。
  - **原版第二算法**：对整批 term 生成约束再求解；只在第一算法抛出 `COERCION_GEN_ERROR` 时才运行。
- **新引擎**：第 7 节的推断。
- **普通类型推断**：`Type_Infer_Context.infer_types`。本 feature 不改它的行为。
- **batch**：一次 `Syntax.check_terms` 调用收到的全部 term（含每个被报告位置的一个 `TYPE` term）。
- **parameter**：类型推断可以赋值的类型变量（`Type_Infer.is_paramT`）。
  - 求解状态里的每个类型都按当前的 substitution 来读：constraint 的一侧、变量的类型、type slot、obligation 的 `type(t)`、`?d`、`?r`、node 的类型。
  - 「一个类型里的 parameter」指：代入当前的 substitution 之后，出现在其中的未赋值 parameter。
- **head**：一个类型最外层的 type constructor。parameter 和类型变量没有 head。**H**：当前 context 的 coercion graph 里 head 的个数。
- **coercion graph**：以 type constructor 名为点的图，每个登记的或推导出的 coercion `C → D` 是一条边，对传递性封闭。
  - 它是原版的 `full_graph` 的传递闭包。原版在声明 coercion 时保持 `full_graph` 封闭，但 theory merge 只取并集（4.3 第 9 条），所以引擎按 context 计算闭包并缓存（第 6 节）。
  - 它的 **weakly connected part**：忽略边的方向后的连通块。
- **subtype constraint** `T <: U`：一个类型为 `T` 的 term 站在期望 `U` 的位置；`T ≠ U` 时那里要插 coercion。
- **position constraint**：parser 为了报告位置而放的 `_type_constraint_`。包在标识符外面时类型是一个 parameter；包在 abstraction 外面时类型是两个 parameter 之间的函数类型。
  - 分隔符的位置被报告时（在 theory 里是这样；读 ML 字符串时不是），它还包在「记号里带分隔符的 mixfix 常量」外面，类型是一个 parameter：在 theory 里 `x # xs` 是 `C[?p](Cons) $ x $ xs`。
  - 包在标识符外面的那个总是有，读 ML 字符串时也有。
- **written constraint**：来自用户所写类型的 `_type_constraint_`。
- **type slot**：`Abs (x, T, b)` 里的 `T`。
- **没有声明类型的变量**：`Proof_Context.def_type` 查不到类型的 free 或 schematic 变量，或者 binder 上没写类型的 bound 变量。
- **没有写类型的变量**：没有声明类型，并且它的任何一次出现上也没写类型的变量。
- **变量的 parameter**：代入当前的 substitution 之后，出现在 free 变量的类型里、不是 term binding 的 schematic 变量的类型里、或某个 abstraction 的 type slot 里的未赋值 parameter。
  - 例：F5 赋值 `?ns := ?a list` 之后，`?a` 就是变量的 parameter。
  - term binding（`let ?x = …`）是 `Proof_Context.def_type` 标成 `_polymorphic_` 的 schematic 变量。`prepare` 给它的每次出现一个新的类型实例，同常量一样，所以它的 parameter 算常量的 parameter。
- **operator obligation**：coercion graph 里有指向 `fun` 的边时，对应用 `t $ u` 的要求：`type(t)` 是函数类型 `?d ⇒ ?r`，或它的 head 有到 `fun` 的 coercion。`type(t)` 还是 parameter 时它**等待**。
- **forced step**：每一种读法都必须走的求解步。**choice step**：在几种读法之间选一种的求解步。
- **insertion point**：新引擎可以插 coercion 的位置（7.3 列出全部四种）。
- **part**（求解状态的）：两个未赋值的 parameter 被一串剩余的 subtype constraint 连起来，就在同一个 part 里。
  - 一个 constraint 连接出现在它两侧的所有 parameter，包括出现在带 head 的类型内部的；不含 parameter 的类型不连接任何东西。
- **waiting part**、**waiting root**、**G**、**typed lower bound / typed upper bound**、**below / above**、**head set**、**region**、**候选 head**、**C2 的性质**、**ready set**、**维护的数据**：在 7.6 定义。
- **fit trial**：把一个候选赋值放到求解状态的一个副本上，只运行它触发的 forced step，看有没有冲突；副本随后丢弃。
- **deferred node**（简称 node）：head 被某个登记的 node kind 认出的应用（第 11 节）。字段访问 `x.f`、concept 的记号都是。
  - 一个 node 的类型的 **result part**：node 自身的类型，即它的 head 作用于它全部参数之后的类型。只出现在这里的 parameter 使它所在的 part 等待（7.6、11.4）。
- **能处理 node 的推断**：Pure 里的一个函数，是普通类型推断的那一遍 walk 加上对 deferred node 的处理（11.3）。它的名字待作者定。
- **walk order**：生成约束时走 batch 的顺序：各 term 按次序；term 内部 operator 先于 operand，从左到右（7.3）。
- **last check**：求解之后，对每个 kind 调用一次 `examine_final`，给它全部已决定的 node（在最终类型上）（11.6）。
- **placeholder**：concept 在 stage −200 的那一步为它还没解析的记号留下的 `Var`；concept 的 kind 认得它。
- **view**：两个 concept 类型之间（或它们的 stand-in 之间）的 coercion，如 `g2m`、`r2m`。
  - 一个 view **丢掉一个类型参数**：它的目标类型里没有它源类型里的某个类型变量（`('a, 'b) module ⇒ 'a group`）。
  - 这些 view **构成森林**：每个 head 之上最多直接有一个 head。
- **D13、D14、D15**：dot_syntax 的方案里的三个决定。D13：一个 node 要等另一个可能改变它的 object 的 node。D14：object 的类型要到 adhoc overloading 之后才知道的情形。D15：一个 node 在「不含它的字段」解出的类型上决定。
- **E0 到 E7**：第 12 节的各类报错。
- **node kind**：一类 node 的登记项（dot_syntax 一个，concept 的记号一个）。
- **E(C)**：把每个已决定的 node 换成它决定出的 term 之后的 batch。
- **R1**：性质「结果等于引擎对 E(C) 的读法」。
- **examination**：在 forced step 的不动点处调用一个 kind 的 `examine`。
- **final round**：再没有别的步骤可走时，把剩下的 node 交给各 kind 的 `examine_final` 的那一步。
- **learning run**：一个 kind 在引擎给它的 batch 上自己跑一遍检查，用来决定类型要到后面的检查才知道的 node（dot_syntax 的 D14 情形）。
- **census**：测量发行版与 AFP 里哪些文本在两种推断下读法不同。
- **stand-in**：探针和测试里代替 concept 类型的声明。
  - `'a mon`、`'a grp`、`'a rng`；coercion `g2m :: 'a grp ⇒ 'a mon`、`r2m :: 'a rng ⇒ 'a mon`。
  - `units :: 'a mon ⇒ 'a set`；`is_grp :: 'a grp ⇒ bool`。
  - 不带类型参数的：`small`、`big`、`s2b :: small ⇒ big`、`on_big`、`on_small`。

## 1. 作者的决定

1. **做成独立的 patch feature**（2026-11-30）：「要做成一个 feature, 用 gh 开 public GitHub repo 建在 @contrib 下，要让 the dot syntax 之后基于此修复 feature 来做其 feature」。
2. **需求**（2026-11-30）：「一个尽可能更完备更好用的 coercion 系统。迭代讨论的目的是得出一个方案，之后你将以此方案来实现」。
3. **名字**（2026-11-30）：feature 叫 `coercion`。GitHub 仓库 `xqyww123/coercion`，目录 `contrib/coercion`，分支 `Isabelle2026/coercion`。
4. **不能按今天的使用量设计**（2026-11-30）：「你不能只看已有的。coercion 很强大的，很可能之后好用了以后到处都会用」。
   - 含义：插 coercion 是引擎的正常工作，不是例外路径；今天文本里 coercion 少，不能用来为开销或较弱的处理开脱。
5. **没写类型的变量不重要**（2026-11-30）：「这种情况相对不是很重要，我们可以一定程度上要求用始终给 variables 给类型，因此你也许可以选取性能更好的那个。我的意思是，在这一点上你可以平衡性能与功能」。
6. **不必遵守原版的行为**（2026-11-30）：「不需要遵守 Isabelle 原本的行为。你认为行为合理即可」；问及范围，答「新引擎整体」。
   - 含义（提问时已向作者说明）：终态只有新引擎；今天读法会变的旧文本由本项目改写，把原来的读法写明；哪种读法合理由会话 coercion 决定并报告。
   - 仍归作者定：名字、每一次 build。
7. **concept 继续用 Isabelle 的 coercion 机制**（2026-11-30，对会话 concept D）：「新的 agent "coercion" 正在修复 Isabelle 的 coercion 机制。你这边继续保留使用 Isabelle coercion 机制」。
   - **登记不等新引擎**（2026-12-02 12:31 UTC，对会话 concept D；它问的是 major parent 的视图「第一版就登记」成 coercion，还是「等新引擎做好再登记」）：「第一版就登记」。
   - 后果：引擎进补丁（10.5 的 TR1）之前，`Complex_Main` 上用 concept 的 theory 由原版读；4.2 里悄悄读成更弱命题的那几类文本，在这些 theory 里实际存在。
   - 换成新引擎读时，这些文本的读法会变：变对，或变成报错。10.5 怎样对待这些 theory 还没定（第 3 节第 15 条）。
8. **评审意见由会话处理**（2026-12-01，看过第四轮评审的意见之后）：「不需要跟我讨论的我交给你自决」。
9. **原版的缺陷不报给 Isabelle 的开发者**（2026-12-02）：问「是否报给 Isabelle 的开发者」，答「不用」。
10. **feature 仓库是否提交由会话决定**（2026-12-02）：「你可以自决是否要提交」。
    - 会话的理解：这说的是 `contrib/coercion` 这个仓库里的 commit；推送到 GitHub（公开仓库）与在 MLML 里登记，没有包括在内。
    - **提交要节制**（2026-12-03 06:18 UTC，对会话 concept B2 说，针对各会话一天几十次的提交；会话在它的转录里核过）：「我让你自决是让你合理地进行行为！于是你就一天 30 个 commits？？？？」。
      - 会话照此的做法（会话的理解，不是他的原话）：只在一件事做完并稳定之后提交，一天至多几次；不做更正上一次提交的提交；他在等回答时不提交。
11. **闸门 1 的数据可以接受；闸门怎样改由会话定**（2026-12-02）。
    - 作者看过闸门的绝对时间和 AFP 里命题大小的分布之后先提议：「我建议你把闸门 1 改成一个根据频率相对合理的曲线，例如按频率加权平均后耗时在 1.2 倍以内」。
    - 会话报告了「按频率加权」的两种读法和小尺寸的实测之后（16:08 UTC），他答：「这个你自决吧。我对你的闸门 1 的数据是满意的。」
    - 会话据此所定见第 2 节第 10 条。
12. **R1 放宽，引擎不改**（2026-12-03 07:52 UTC）：「按你建议来吧」。
    - 他答的是会话的建议。会话先讲了 R1 是 dot_syntax 计划 6.0 节的需求搬过来的、它与 D15 在一类文本上不能同时照字面满足、三条出路（第 3 节第 18 条），然后建议放宽 R1。
    - 所定的内容：带 node 的文本的读法，等于引擎读这样一份 E(C) 的读法：每个决定都写明，并且决定之前已经取定的类型保持不变。在「决定之前有类型被从上方取了值」的文本上，这可以不同于引擎直接读 E(C) 的读法。
    - 没有包括在内：R1 放宽后的确切陈述与它的论证（设计稿第 6 节，重写后再评一次）；第 3 节第 19、20、21 条。
    - **会话当时对他说的有两处不准；他知道之后确认仍取放宽**（2026-12-03 09:45 UTC）：「赞同 R1 仍然放宽」。
      - 两处是第 9 轮评审查出、会话实跑确认的（第 3 节第 22 条），会话向他讲了之后问：仍然放宽，还是改成带 node 又需要 coercion 的文本都再解一遍。
      - 上面「所定的内容」那句不够：引擎还保留着每个 node 被决定时自己的 operand 类型，作为它的参数的类型的上界。只说「已经取定的类型保持不变」，会把一些文本的读法说错。
      - 「只在决定之前有类型被从上方取了值的文本上不同」说窄了：只做过从下方取值的 choice step、甚至一个 choice step 都没做过的文本，读法也可以不同于引擎直接读 E(C)。
      - 他确认时被告知「受影响的类型仍是那两类：没写类型的变量，没有带类型下界的多态常量」。第 10、11 轮查出这也说窄了（第 3 节第 22 条）；第 10 轮查出的部分已在 2026-12-03 告诉他，第 11 轮查出的一处待告知。两轮的裁判都认为这不改变他的决定。
13. **去掉 `Cons`、`Nil` 的专门规则**（2026-12-03 09:45 UTC）：「赞同去掉这条规则」。
    - 他先问了这条规则（原第 2 节第 14 条）：「为什么？这么搞特殊是不是不太好？coercion 引擎加载时有 List theory 了吗？」会话答了三问并建议去掉，另列了「改成声明式」与「保持现状」。
    - 所定的内容：引擎不认识任何 HOL 常量；list 像别的嵌套项一样读。
    - 他被告知的代价：没写类型的元素的类型会随它在 list 里的位置而变；元素都有类型时，coercion 落在元素上还是写成尾部上的 `map` 会随顺序而变。

## 2. 会话按授权所作的决定

依据第 1 节第 5、6、8 条。标准：读法合理、不依赖书写先后、不违背写出来的类型、开销小。
这些都已报告作者；作者可以推翻任何一条。

1. **过渡分五步，终点只有新引擎**（10.5）。
   - 在默认值翻转之前，新引擎只对「为它写的新文本」打开；本项目在过渡开始时已有的 session 与发行版一样，先普查、再改写、最后才切换。
2. **没写类型的变量的类型规则**：常量实例先取它那些有类型的操作数之上的最小类型；然后变量取它所有用处之下的最大类型（7.6）。
   - 例：`sqrt x = 2 ∧ x ≤ card A` 里 `x :: nat`，读成 `sqrt (real x) = 2 ∧ x ≤ card A`。
3. **变量先于没有下界的常量实例**（7.6 的 C2 先于 C3）保留，因为它保证性质 P6。
   - 例：`0 < sqrt (n div 2) ∧ P_int n`（`P_int :: int ⇒ bool`）读成 `sqrt (real (n div 2))`，与声明 `n :: int` 后相同。
4. **条件 3**（7.6）保留，按需计算，不维护单独的数据。
5. **fit trial 对每个 head 都做**。
6. **同一轮里互相冲突的最小值报错**，不设修补规则。
   - 例：`x = q ∧ x = r`（`q :: rat`，`r :: real`，`x` 没写类型）报错，要求给 `x` 写类型。
7. **算术里 coercion 包在整个子项外面**，不采用 Lean 把 coercion 放到叶子上的规则。
   - 例：`∀n::nat. sqrt n ≤ n - 1` 读成 `sqrt (real n) ≤ real (n - 1)`；要实数减法就写 `real n - 1`。
8. **node 的 R1 靠论证加审计**，不为它多做一次推断；last check 仍按构造成立（11.6、11.8）。
9. **过渡期内，原版推断遇到含 node 的 batch 就报错**，由该 kind 的 `report` 给出文本（11.7）。
10. **开销的条件**（13.4；依据第 1 节第 11 条）：
    - 进补丁之前要通过的是：闸门 2（整个检查对原版，最多 2 倍）与 T14 (a)（操作计数不随长度增长）。两者都已通过。
    - 闸门 1 改成按语料加权，在 census 之后判定（阶段 2），不是进补丁的条件：在典型语料上（AFP 里开着 coercion 的 theory），全部类型检查的总耗时，新引擎不超过「coercion 都已写明、只用普通类型推断」的 1.2 倍。
      - 命题的大小与需要 coercion 的比例都取语料里的实际频率；不需要 coercion 的命题上引擎不运行，计为 1 倍。
      - 为什么不取「只按命题大小加权、假定每个命题都需要 coercion」：那样的结果就是每条 constraint 上的常数倍本身（13.4），与频率无关；它问的是引擎要不要重写状态，而作者对这组数据满意。
    - 原来的闸门 1（引擎对普通类型推断在 T* 上，最多 4 倍）的倍数、以及整个检查上 T 对 T* 的倍数，每次照量、记录在 13.4，用来发现退步，不作条件。
    - 以后若语料里 coercion 多到按语料加权的闸门不通过，再把求解器的状态换成更省的表示：那不改变任何读法，有 T14 (b)、(c) 护着。
11. **写在没声明变量某次出现上的类型，两条规则并存**：concept 类型由 concept 在 stage −200 的那一步先读；其他类型按 7.2 的步骤 2b。
12. **引擎接受 kind 在 final round 里做选择**（`Choose`）；性质 P4 只对没用到 `Choose` 的 batch 成立。
    - 用到 `Choose` 的文本是否依赖书写先后，取决于那个 kind 的策略。concept 的 kind 现在不答 `Choose`（第 3 节第 5 条）。
13. **stage 0 标准检查的第二遍运行不由本 feature 省掉**。
14. **list 没有专门的规则**（作者定，第 1 节第 13 条）。引擎不认识 `Cons`、`Nil`，也不认识别的 HOL 常量；list 像任何嵌套的项一样读。
    - `[a, b, c]` 是嵌套的 `Cons a (Cons b (Cons c Nil))`；里面每一段是外层 `Cons` 的一个 operand，那里是普通的 subtype constraint。
    - 后果一：没写类型的元素的类型随它在 list 里的位置而变。`[r, i, y]`（`r :: real`，`i :: int`，`y` 没写类型）里 `y :: int`，`[y, r, i]` 里 `y :: real`（原型实测）。
    - 后果二：元素都有类型时，coercion 落在元素上还是写成尾部上的 `map`，随顺序而变；意思相同。
    - 所以 P4 不包括 list 的元素的次序。
      - 没有哪个元素是没写类型的变量时，含义相同，term 不同（10.1 第 6 种）。
      - `Coercion_Examples.thy` 的第 70、84、110、125、129 行就是这样。
15. **不做预检，不做深度防护**；终止只靠「创建的 parameter 个数」一个防护（7.4）。
    - 代价：没写类型的自应用（`f f`）从立刻报 occurs check 变成稍后报 E6。
16. **一轮里有好几个选中的 parameter 都没有取值时，报其中类别最小的那个错误**（E2、E3 先于 E4；7.6）。
    - 所以报哪一类错误不依赖书写先后：`z < 1 ∧ fcz z ∧ fpa x ∧ fpb x`（13.5 的 T9）的两种顺序都报 E3（`x` 没有类型可取），而不是一种顺序报 E4（`z` 有歧义）。
    - 理由：先报写一个类型也消不掉的错误。
17. **路径上的复合 coercion 由 F3 沿路径逐步走出来，不用原版推导出的表项；补丁同时修正原版的 `transitive_coercion`**（第 6 节；4.3 第 19 条）。
    - 修正只把今天的报错变成读得出：有的声明今天本身就失败，有的文本因为推导出的 coercion 的源类型被压窄而读不出。
18. **小的 batch 先按扫描的方式求解**（2026-12-02；作者问「小尺寸上你可以针对性地再优化一下吗？」之后所定；数据在 13.4）。
    - 生成的 subtype constraint 不超过 256 条的 batch，先由「每一轮按定义扫一遍」的求解器（原型的参考版本）来解；它读过的量超过「10 × 生成的条数 + 256」时，从它最近的一个不动点把状态交给增量的求解器接着解。超过 256 条的 batch 一开始就用增量的求解器。
      - 这两个数是量出来的（`small_sizes/solvers_new_bounds.txt`，15 个族，N = 1 到 40）。最初取的是 64 条与「4 × 条数 + 128」；把扫描本身改省之后（下面「又改掉的几处」）重量，才改成现在的。
      - 读过的量 = forced step 每一遍读的 constraint 条数 + 每次扫描读的 constraint 条数、变量的类型的个数、在 G 上走到的 parameter 数。
      - 交接带上轮数和「此前各轮选中的 parameter」（第 12 节「改报成 E4」要用）。两种求解器的状态本来就能互相转换（快版本从一个生成好的状态起步）。
      - 最近一个不动点之后扫描已经做了的那一段（做到一半的一轮，或做到一半的 final round）被丢掉，由增量的求解器重做；它的大小不超过上限。kind 的 `examine_final` 不会因此多跑：答案在备忘里（11.5）。
      - 原型的操作计数在交接时退回到那个不动点的值，只留下读过的量：这样无论在哪里交接，计数都与参考版本的相同，测试可以逐项比较（13.5 的 T14 (d)）。
    - 理由（实测）：决定谁快的是轮数，不是长度。
      - 轮数不随长度增长的文本（每条 constraint 读 1 到 10 次就解完）：扫描的方式在量过的各个长度上都比增量的快，N = 1 到 5 时约快一倍，N = 20 到 40（40 到 240 条）时快 1.2 到 3 倍，因为不必建那二十多张表。
      - 轮数随长度增长的文本（族 3、5、6、12、13、15）：扫描每一轮都把全部 constraint 读一遍，是平方的；N = 10 起增量的更快。所以要有上限和交接。
      - 上限取「每条 constraint 约 10 次读」：量出来两种方式打平的位置在每条 10 到 17 次。
    - 代价：轮数多的文本要先白扫到上限才交接，比只用增量的慢，实测 N = 10 到 40 时 1.2 到 2 倍。事先不知道轮数，这个代价免不了：上限取在两种方式打平的位置时，最坏是 2 倍。
    - 只把扫描限制在 256 条以内的原因：它还有读过的量看不见的开销，合并在 substitution 里连成的长链使每次读变贵（族 14：每次读的耗时随 N 增长，N = 40、242 条时扫描仍略快于增量的，再大就反过来）。256 条以内这一项有界。
      - 语料里超过 256 条的命题极少（13.4：AFP 的命题 99.9% 不超过 126 个词）。
    - 两条求解路径都成为正式路径，所以交接要有测试：13.5 的 T14 (d)。
    - 同时改掉的一处：unifier 的报错文字（要打印类型）改成用到时才生成；原来每次推断在「尝试」的第一处冲突都白拼一次，`admits` 的判断在失败时也一样。
    - 分阶段计时之后又改掉的几处（2026-12-02；计时在 `small_sizes/phases_before.txt`，改之后的数在 13.4）。它们都不改变读法：
      - coercion 路径的第一步记在 context 里，不再每次检查重算（P11）。
      - 候选的条件 2、3 用到才测（7.6）。每个 head 之上、之下的 head 按 7.6 要的次序排好，记在 context 里，每一轮不再排序。
      - 一轮（或一个 final round）交回的状态已经在 forced step 的不动点上，下一轮开始时不再把全部 constraint 过一遍来确认。
      - 扫描时 part 的图只在有 waiting root、或一轮冲突要按 part 报错时才建。
      - 扫描时「下方有带类型的下界」「上方有带类型的上界」这两个集合每次扫描各在 G 上走一遍算出，不再对每个 parameter 各走一遍。
      - 每次检查开头只把 batch 走一遍来收集变量的类型；「创建 parameter 的上限」（7.4）到求解器第一次要创建 parameter 时才算；操作计数的报告到有人要时才生成。
    - 现状：已在原型的正式文件里（求解器的取值 `"auto"`；原型的默认仍是参考版本，补丁里的引擎用 `"auto"`）。
      - 原样、快版本的三种设置、`"auto"` 的两种设置（默认的界限；每个 batch 读过 24 之后交接、加 T14 (b) 的对照）下全部测试通过。
      - 针对交接的两个变异体都被抓到；「交接之后轮数从 0 重新编号」按 13.5 的分析不做成变异体。
      - 这些改动之后全部 90 个变异体重跑过一遍（2026-12-03，`mutants_rerun/`）：89 个被抓到，对照组通过，没有加载失败的。
        - 漏网的一个是「交接时不带此前各轮选中的 parameter」；原因与补上的测试在 13.5 的 T14 (d)。补了之后它被抓到，对照组与五种设置的全部测试通过；其余 89 个没有在补过的测试上再跑（测试只增不减）。
      - 去掉 `Cons` 规则之后（2026-12-03）：变异体剩 88 个（针对那条规则的两个去掉了）；对照组与五种设置的全部 48 个测试通过。
        - 八个记录文件里变了的行都是 list 的读法；P4 的检查不再调换 list 的元素。
        - 其余 88 个变异体没有重跑：上一次全部重跑时，它们各自最先被抓到的那段文本都不是 list 的文本，那些文本的读法没有变。
      - 还没有做：这些改动之后整个检查上的倍数（13.4）；在空闲的机器上把 13.4 小尺寸的数重量一遍；族 4 的时间。
19. **第 7 轮评审里裁判留给作者的两条，会话按授权定了**（2026-12-02，依据第 1 节第 8 条与当天的「不需要跟我讨论的你自决」；作者可以推翻）。
    - 所选的 term 要满足的条件（11.2 的保证，kind 可信、引擎不检查）：取裁判的 (b)。
      - 它的类型是 head 的类型（prepare 之后）的实例；它里面没有任何活动 kind 认得的 head；它里面没有带 `coercion_args` 条目的常量；作用于 node 的参数之后不以 `Cons` 或 `Nil` 为头，也没有参数落在它里面某个 `Cons` 的尾部。
      - 每个参数恰好用一次；例外：一个 free 或 schematic 变量作参数，而它在 batch 里的每次出现都是「所选的 term 不用的参数」时，可以不用（dot_syntax 的 payload 是这种）。
      - 给 dot_syntax：carrier 要在 payload 和 object 上都带 `-`。给 concept：所选的 term 要用到它抄进 node 前几个参数里的每个结构 term。
      - **「恰好用一次」与「里面没有活动 kind 认得的 head」两句对 concept 的记号不够用，重新打开**（concept D 当天的答复；第 3 节第 16 条）。在那一条定下之前，不把这两句当作 concept 的 kind 满足的前提，也不写进 11.2。
    - `Decide` 与 `Choose` 只带 term，不再带类型：`Decide of term | Refine of typ | Choose of term | Wait`。stage 0 把 term 的类型的新实例与 `T` unify。

## 3. 待定事项

要作者定的：
1. **名字**。在作者给出别的名字之前，方案用下面这些。
   - 选项：`coercion_legacy`、`coercion_census`（两者过渡结束时删除）、`coercion_trace`。
   - 文件与 structure：`src/Tools/coercion_inference.ML`、`Coercion_Inference`。
   - Pure 的接口：`Type_Infer_Context.decision`（`Decide`、`Refine`、`Choose`、`Wait`）、`node`（`head`、`typ`、`args`）、`node_kind`（`active`、`recognize`、`examine`、`examine_final`、`report`）、`add_node_kind`。
   - 能处理 node 的那个推断函数的名字（dot_syntax 的原型叫它 `Type_Infer_Context.standard_check`）。
   - 测试 theory：`HOL/ex/Coercion_Inference_Test.thy`。
   - 一个仅测试用的 configuration option（13.5 的 T5、T14 用它）；暂名 `coercion_reference`。
2. **每一次 build 的命令**（会话不自行 build）。
   - 阶段 1：在私有树里 build `HOL` 与 `HOL-ex`。
   - 过渡步骤 TR2：census 第一次运行。TR3：第二次运行及改写后的重复运行。TR4：默认值翻转后的重建。
3. （已定：原版的缺陷不报给 Isabelle 的开发者，第 1 节第 9 条。）
14. （已定：原来的闸门 1 不再是进补丁的条件，改成按语料加权、census 之后判定；第 1 节第 11 条、第 2 节第 10 条，数据在 13.4。）
18. **R1 取什么形式**（第 8 轮评审提出，2026-12-03；**已定：出路一**，第 1 节第 12 条；实测与细节在第 16 条「第 8 轮评审的结果」）。下面留着当时的三条出路，供重写 11.1、11.8 时对照。
    - 事实（实测）：现行计划下，带 node 的文本可以读成与它的 E(C) 不同的读法而不报错。11.1 的 R1 与 11.8 的论证因此不成立。
    - 出路一：R1 改成「相对于决定之前所做的选择」。读法等于引擎读这样一个 E(C)：每个已决定的应用的类型固定成决定时 node 的类型，每个 parameter 保持最后一个决定应用时的值。引擎不改。
      - 代价：把一个决定写明之后，文本别处没写类型的变量、或没有带类型下界的多态常量的类型可能变（不会变成报错，决定本身不变）。
    - 出路二：只要还有未决定的 node 能约束某个 part，从上方取值的 choice step（C2、C3）就不在那个 part 里选。R1 照 11.1 原样成立。
      - 代价：7.6 与 11.4 里多一种等待，要单独设计与评审；这类 batch 多一次 final round；`on_rl xs ∧ xs.mem n` 的读法变成 E(C) 的（`xs :: nat list`）。
    - 裁判建议出路一。
    - 出路三（会话提出，没有经过评审）：一个决定若是在某个从上方取值的 choice step 之后才应用的，就把这个 batch 再解一遍，这一遍从一开始就带着全部决定；结果取第二遍的，last check 照旧在最终类型上确认每个决定。
      - R1 照 11.1 原样成立，而且是按构造成立；不需要新的等待，也不需要给 kind 加保证。
      - 代价：这类 batch 多解一遍；与 11.1「含 node 的 batch 必须只花一次推断」和第 2 节第 8 条「不为 R1 多做一次推断」相抵，要改这两句；有的文本会从「读得出」变成 last check 的报错。
      - 不能只在「决定之前做过从上方取值的 choice step」时才再解：只做过从下方取值的、甚至没做过 choice step 的文本，读法也可以不同（第 22 条的实跑 `csame x9 i`、`hh x9 n`）。所以这条出路要对每个带 node 又要由求解器读的 batch 都再解一遍。
    - 出路二因同样的例子不能让 R1 照 11.1 原样成立（第 9 轮裁判，B.1 与 D.0）。
    - concept D 说它最低需要三条（它的技术看法）：结果恰是 E(C) 加上引擎插的 coercion，决定不被换掉；不需要任何 coercion 就读得出的 E(C)，带 node 读出来是同一个项；读法不依赖符号在文本里的先后。出路一若保住这三条它可以接受。
      - 这三条在出路一下是否成立，还没有论证（重写设计稿第 6 节时论证）。
19. **`#` 与 `[]` 对引擎不再特殊**（已定：作者去掉了 `Cons` 规则，第 1 节第 13 条）。引擎这边不需要 concept 拒绝顶替它们，11.2 里关于 `Cons`、`Nil` 的保证也去掉了。
    - 仍有一条对所有符号都成立的限制：被 concept 顶替的符号，几个候选对类型的要求结构不同时，运算数之间需要 coercion 的文本会报错（11.8「候选之间共享结构不同的 kind」）。`#` 被顶替后也是如此。
    - concept 要不要为了导入者的方便而不许顶替 `#` 与 `[]`，是 concept 那边的问题，由 concept D 与作者定；已告知 concept D。
20. **所选的 term 里带 `coercion_args` 条目的常量由谁管**（第 8 轮评审；没有定）。
    - 引擎管（裁判建议）：应用一个决定时，比较每个参数所在位置按 7.3 该有的许可与 node 的许可，不同就算这个决定冲突。11.2 里那条保证去掉。
    - concept 管：它拒绝这样的候选；那条保证留着。
    - concept D 同意引擎管，并请求 `Decide` 冲突时也经 kind 的 `report` 来报（现在 11.5 是引擎直接报 E7）。没有定。
21. node 视图新入口的名字（设计稿暂名 `inst`）：并入第 1 条的名字清单。
22. **放宽后的 R1 的确切形式，与会话当时说错的两处**（第 9 轮评审 D.0，2026-12-03；已定：作者知道之后确认仍取放宽，第 1 节第 12 条）。
    - 确切形式比会话当时对作者说的多留一样东西：每个 node 被决定时自己的 operand 类型，继续作为它的参数的类型的上界。
      - 这不是新的设计：引擎本来就这样做（11.4：决定之后 node 自己的 operand constraint 留着），而且撤不掉。不这样说，陈述对现有的引擎就是错的。
      - 实跑（今天的原型，三个求解器相同，`round9/probes/r9_probes.txt`）：`csame x9 i`，`csame :: 'a ⇒ 'a ⇒ bool` 是 node 的 head，`i :: int`，`x9` 没写类型，kind 定成 `c2r :: real ⇒ real ⇒ bool`。读成 `c2r (real_of_int x9) (real_of_int i)`，`x9 :: int`；直接读 E(C) `c2r x9 i` 是 `x9 :: real`。
      - 这里 `x9` 的类型不是决定之前取定的：决定之前 choice step 只从下方把 node 的 operand 类型取成了 `int`，`x9` 是决定之后在这个上界之下取的。
    - 读法不同于引擎直接读 E(C) 的文本，比当时说的宽。
      - 只做过从下方取值的 choice step：上面的 `csame x9 i`。
      - 一个 choice step 都没做过：`hh x9 n`（`hh :: 't ⇒ 't ⇒ 'r`，第二个 operand 不许 coercion，`n :: nat`）读成 `x9 :: nat`，E(C) 读成 `x9 :: real`（实跑）。
      - 差别从哪里开始（第 10、11 轮；设计稿 6.4，只有概要的论证）：
        - 文本里没有带类型的东西从下方约束它的类型或类型的一部分：没写类型的变量；`THE`、`undefined`、`[]`、数字这类多态常量的实例（实跑 `csame undefined i`）；
        - 一种 coercion 之后的类型：目标类型里有源类型里没有的类型变量的 coercion 不从下方约束什么（agent 实跑）；
        - 所选的 term 带进来的这样的类型；
        - head 在某个 operand 不许 coercion，而它声明的类型在那里不是「只出现这一次、sort 是 `{}` 或 `type` 的类型变量」（实跑四种，每个变量都写了类型）。
      - 差别可以波及这些类型约束到的任何类型，带类型下界的也在内。
      - 直接读 E(C) 也可以在带 node 的文本读得出的地方报错（实跑 `x = q ∧ hq x r`）。
      - 今天的两个使用方碰不到后两种起点。
    - 带 node 的文本还可以在 E(C) 读得出的地方报错，情形比 11.8 写的多（实跑三例：`hh i n`；`on_ib f9 ∧ cnode f9 ∧ sqrt k0 = 0`；`finite (insert n S9) ∧ dot_smem S9 r`）。这在现行计划下就是如此。
    - 第 18 条的另外两条出路的代价因此也变了：见那里。

别的会话已确认的（concept D，2026-11-30；是它的技术意见，不是作者的决定）：
4. `args` 足够 concept 的带下标形式；它的 `examine_final` 不打算用 `batch`。
   - 前提是 concept 自己在 stage −200 把要比较的结构 term 抄进 node 的前几个参数里。这一部分 concept 还没有代码，也还没写到那个细度；若情况有变，它会在原型做 node 之前告知。
   - 所选的 term 要不要用到抄进来的每个结构 term，以及结构 term 还作不作参数：第 16 条。
5. concept 的 kind 在类型挑不出候选时**报错，不答 `Choose`**（concept D 2026-12-03 更正；会话在它的两份计划里核到了它引的那句）。
   - 作者 2026-11-09 给 concept 定的是「仍未决定的占位一律报错，不按优先级兜底」。候选的先后只在两个候选类型相同时起作用。
   - 所以 concept 的 kind 在 final round 里只在类型能唯一确定候选时答 `Decide`，其余不回答，由它的 `report` 给出报错。它现在不需要「各处同时取最先的候选」那一轮。
   - 「类型挑不出时取最先的候选」是 concept D 自己的提议，作者没有接受，在它的计划里是待定的一条。本计划此前把它记成了 concept 已定的做法，是错的。
   - 引擎的 `Choose` 入口留着：T11 的 stand-in 用它；作者以后若接受那个提议，concept 也用得上。
6. concept 在 stage −200 的那一步，在别的 kind 的 learning run 里再次运行时，不改变「它自己的未决 placeholder 已被换成 free 变量」的 batch（在它的模型上实测；类型里还含 parameter 的 batch 未测，有论证）。
7. concept 的 kind 的 `report` 的文案（记号没定下来、原版推断生效、选择之后冲突，三种情形）由 concept D 起草、作者批准。

要别的会话确认的：
8. **dot_syntax 的会话**（它重建时）：11.8 的对应表；尤其是用追加 free 变量的办法记录 object 的类型。
   - carrier 的 `coercion_args` 要写成 `- -`：object 带 `-`，payload 也带 `-`。dot_syntax 今天的 carrier `dot_access` 没有 `coercion_args` 声明（它的方案 `DOT_SYNTAX_PLAN.md` 里「`update_coerce_arg` 读到的头部是没有声明的 `dot_access`」一句）。
     - object 带 `-` 只使 object 那一处是等式，object 内部照样能插 coercion（11.4）。
     - payload 是 node 的第一个参数，所选的 term 不用它。它不带 `-` 时，它那里的 subtype constraint 使 node 在每个不动点都不够条件检查，每个字段访问都要等到 final round。
     - 原型实测（stand-in 的 `pdot pl p`）：`- -` 时 `on_real (pdot pl p)` 读成 `on_real (real (px p))`，1 次求解、0 个 final round；payload 不带 `-` 时读法相同，2 次求解、1 个 final round。
     - 「所选的 term 可以不用 payload」靠的是第 2 节第 19 条里「恰好用一次」的那个例外；那一句还没定下（第 16 条），对 dot_syntax 的 payload 没有人提出异议。
   - last check 的开销：kind 的 `examine_final` 若每次都跑 learning run（11.8 的对应表是这样写 dot_syntax 的），last check 就要再跑一次（11.6 的例子：两次而不是一次），11.1 已批的倍数要按这个重算。它若先按类型决定、只对类型定不了的 node 跑 learning run，last check 在最终类型上不需要 learning run（原型的 stand-in 是这样，实测一次）。
9. **concept D 尚未提出的一问**（等 concept 的方案里 zone C 的 instance 表定下来）：`Decide t` 里的 `t` 能否含有取自结构参数的子 term（如 `group.sub G H` 里的 `G`、`H`），引擎怎样对待 `t` 内部的类型。
   - 若可以，备忘（11.5）怎样保存这样的答案：它里面的 parameter 要按 key 的重命名映射回去。
   - 取来的子 term 里含未决的 placeholder 时（`args ()` 把内部未决的 node 写成它的 head 作用于它的参数）：第 16 条 (C)。
15. **TR1 之前写下的 concept theory 怎样过渡**（会话与 concept D 定；起因是第 1 节第 7 条的「第一版就登记」）。
    - 10.5 的 TR1 把用 concept 的 theory 都当成「TR1 之前没有读法」的文本，让它们在头部写 `coercion_legacy = false`。
    - concept 的第一版先于 TR1，所以 TR1 之前写下的 concept theory 已有原版的读法，上面的前提对它们不成立。
    - 要定的：它们像 TR1 时已有的 session 那样先 census 再改写，还是在 TR1 直接改由新引擎读、逐段核对读法变了的文本。
    - 前一种做法受一件事限制：concept 改用 node 接口（11.2）之后，原版读不了含 node 的 batch（第 2 节第 9 条），所以要先问清 concept 何时改用 node。
16. **所选的 term 的条件怎样容下 concept 的记号**（concept D 2026-12-02 提出；会话与它定，定之前第 2 节第 19 条里相关的两句不生效）。它说常见情形合得上：不带下标的 `x * y`，候选是闭的项（如 `monoid.mult (group.monoid G)`），结构项写在候选里面，node 的参数只有 `x`、`y`。合不上的：
    - (A) 候选里带 loose `Bound`：`∀M. group M ⟦structure⟧ ⟶ x * y = y * x` 的候选是 `monoid.mult (group.monoid M)`，`M` 由 node 外面的 binder 绑定。
      - 会话的答复：允许。引擎要为此记下 node 所在处各 binder 的类型（11.4 原有这一句，阶段 0b 第一步时因为「没有用到」删掉了；现在放回）。原型还不支持，要补上并加测试。
    - (B) 结构项作 node 的参数、而来源不止一个时（`?p K1 K2 x y`），每个候选只用自己那个来源的结构项，不论选哪个都有参数没用到；这些结构项在 batch 别处也出现，不属于现有的例外。
      - 会话的初步想法（未定）：把例外放宽成「没用到的参数是 E(C) 里本来就有的 term 的一份拷贝（同样的 binder 之下、同样的 coercion 许可的位置）」，这样它生成的约束 E(C) 里已经有。要先核对「同样的许可」是否总成立，以及拷贝里多态常量的新实例会不会改变共享变量的类型。
      - concept D 的另一个提议：kind 在 `Decide`、`Choose` 时说明哪些参数被丢掉，由引擎撤掉它们的约束。裁判的看法是引擎没有「每条约束来自哪里」的记录，撤不掉（`round7/JUDGE.md` B.1）。
    - (C) 结构项里自己含未决的 placeholder：第二个标记的结构项是 `quotient N`，`quotient` 是由第一个标记读的名字，−200 定不下来时是 node `?q N`；`*` 的一个候选 `comm_group.mult (?q N)` 里就有活动 kind 认得的 head。
      - 要定的：候选里出现「batch 里已有 node 的同一个 head 的一份拷贝」算不算违反；若算，kind 就得等里面那个 node 定下再交出候选，而它要通过参数才看得到已决定的项，于是又落到 (B)。
      - 现状：原型生成所选的 term 的应用时不在其中找 node，所以候选里的 `?q N` 会原样留在结果里；这种情形现在不支持。
    - 另一个小的：带下标的 `k⇘r⇙` 而 `k` 的表项不提结构时，所选的 term 不用参数 `r`。concept D 说它可以在 −200 就定掉而不建 node（`r` 的 concept 那时已知时）。
    - **concept D 随后提出的解法**（2026-12-02，设计层面，没有代码）：引擎在 `examine` 与 `examine_final` 里给 kind 一个按 head 查的入口：「这个 head 的 node 已经定成了哪个 term，没有就是 NONE」。
      - 它的 kind 就可以：候选里含未决的 head 时答 `Wait`；查到已定，把候选里那个 head 换成已定的 term（再 beta 收缩）之后交出。交出的候选里没有活动 kind 认得的 head。
      - 加上 (A)，concept 的 node 不再需要把结构项作参数：结构项（带下标时的 `r` 也是）都写在候选里，node 的参数只剩运算数，每个候选恰好各用一次。(B) 和那个小情形对 concept 就不出现，第 2 节第 19 条的两句可以照原样留着。
      - final round 里里面那个还没定时，它的 kind 把里面的 head 换成它自己最先的候选再交出（它自己的事）。
      - 它要引擎保证的一点：一个 node 定下之后，在等它的 node 会再被检查。
    - 会话还没有定。要先想清的：
      - 再检查由什么触发：现在的标记只给「参数里包含刚决定的 node」的 node（11.4）；按 head 查的 node 不在此列。一种做法是把「哪个未决 node 查过哪个 head」记下来，那个 head 的 node 定下时标记它们。
      - 所选的 term 带 loose `Bound` 时（(A)），它的 `Bound` 是相对那个 node 所在位置的；换到 binder 层数不同的另一个 node 处就不对。kind 不知道各 node 的 binder 层数。
      - 「同一个 head 的各个 node 答案相同」是 kind 的保证；只有一部分已定时入口返回什么。
      - 这是对 11.2 接口的扩充（已评审过的设计），dot_syntax 是否也用得上。
    - concept D 对其中两点的答复（2026-12-02，设计层面，没有跑过）：
      - loose `Bound`：里面那个记号的候选会带（`group.quotient (Bound k)`）；两个 node 不总在同样的 binder 之下，谁深谁浅都可能（例：`∀N. (∀w. comm_group (quotient N) ⟦structure⟧ ⟶ P w) ∧ x * y = y * x`，`*` 的 node 在一层 binder 之下，`?q N` 的在两层之下）。
        - 它保证：它会代入的那个已定的 term 里，每个 loose `Bound` 指的都是同时包住两个 node 的 binder（一个标记的范围是它的结构项提到的 bound 变量里最靠里的那个 binder 的体）。
        - 所以按层数差平移 `Bound` 总有意义。两种做法：引擎按查询方的位置调好再返回（每个 loose `Bound i` 改成 `Bound (i + 查询方的层数 − 决定处的层数)`，只做算术，不验证；它倾向这种）；或引擎返回 term 与决定处的层数，并把查询方 node 的层数告诉 kind。
        - 它那边还缺一条规则（它的待办）：结构项里含 −200 定不下来的 placeholder 时，标记的范围按各候选提到的 bound 变量里最靠里的那个定。
      - 各份拷贝同答：成立。候选列表属于 head、只记一份；它的 kind 在 `examine` 与 `examine_final` 里都先查自己这个 head，已有决定就照它答（请把这一条写进 kind 的约定）；各份拷贝的类型由同一个 parameter 绑在一起。
    - **三份独立的设计方案与会话的提议**（2026-12-03；三个提示词相同的 agent 各自给出，都没有跑过；全文与对比在 `lookup_design/`，第 16 节）。没有定：concept D 答复了六个问题、提了两个前提、读了设计稿（都在下面）；完整的设计稿是 `lookup_design/DESIGN.md`，第 8 轮评审在进行，评审之后报作者。
      - 三份都不采用「引擎把另一个 node 已定的 term 平移后交给 kind、由 kind 代入候选」。
      - 三份都主张：所选的 term 里活动 kind 认得的 head，由引擎当成一个新的 node 照常决定，「里面没有活动 kind 认得的 head」这条保证取消；所选的 term 里的 free 与 schematic 变量就是 batch 里同名的变量；stage 0 与 −100 一样，靠走一遍所选的 term 的应用来应用一个决定。
      - 三份都指出：结构项一旦写进候选，它的类型就不在 node 的类型 `T` 里，kind 没法按类型挑候选；「按 head 查 term」给不了这些类型。
      - 会话提议的方向（其中两份的主干）：引擎把所选的 term 当作写在 node 那个位置上的正文来读（在 node 的 binder 之下，所以候选可以带 loose `Bound`）；node 视图加一个只读入口 `var_typ: term -> typ option`，问一个 `Bound`、free 变量或 schematic 变量当前的类型，读过的类型变了就再检查这个 node；结构项写在候选里，node 的参数只留运算数；「每个参数恰好用一次」照第 2 节第 19 条留着。
      - 第三份的另一条路：所选的 term 保持闭的，结构项里的变量仍作 node 的参数（类型照旧经 `T` 传给 kind），「恰好用一次」对「没写类型的变量」放宽，另加一个按 head 查已定的闭项的入口。会话没有取它：它要 kind 守一条细的类型条件，并使作用域里每个结构项的每个变量都成为每个记号 node 的参数。
      - 这个方向新带来的一种报错（不是另一种读法）：所选的 term 给 batch 里某个变量加了上界，而此前的 choice step 已把它的类型取得太高；E(C) 读得出。
    - **concept D 的答复**（2026-12-03，技术看法，D 区没有代码、没有跑过）。它接受会话提议的方向，条件是两个前提；做不到时它宁可把结构项留作参数（第三份的路）。
      - 它更正了自己前一天的话：结构项作 node 的前导参数原是为了三件事。结构项的类型进 node 的类型 `T`，kind 才能按类型挑候选；一个标记的结构项只有一个类型，被抄到几处时各份与标记那一处共用一个 parameter；结构项里外的 view 由正式的推断来补。
      - 前提甲：kind 要读得到每个来源的结构项当前的类型，复合的（`quotient N`、`G.sub H`）也要。它在 −200 给每个标记的结构项挂了一个 parameter `?k`，要一个入口问「这个类型现在实例化成什么」。
      - 前提乙：所选的 term 里那份结构项的类型必须等于标记那一处的类型。例：`assumes "group free_grp" (structure) shows "x * y = y * x"`，`free_grp :: 'a group` 是多态常量；候选 `monoid.mult (group.monoid free_grp)` 里的 `free_grp` 若取新实例，读出来的 `*` 就不在假设说的那个群上，而且不报错。所以它要能在所选的 term 里写 batch 里已有的 parameter，并且不被换成新实例。
      - 同一个 placeholder 在 batch 里作几个应用的 head：通常一个；可以好几个（某个符号在 −200 只剩一个候选时当场换成条目，结构项原样抄进去，几处可以在不同的 binder 深度）；可以一个都没有（只标记不加前提的写法 `t ⟦structure: C K⟧` 被 binder 限住范围时，−200 当场去掉标记，`K` 里未定的 placeholder 只出现在别的候选里）。
      - 候选里的 loose `Bound` 相对 placeholder 被建出来的位置。它要「一个 placeholder 只有一个决定、由引擎平移到每个出现处」，并保证这些 `Bound` 指的 binder 包住每个出现处（它那边还欠一条规则）。
      - 只给类型、不给 term 够用（有前提甲时）。R5 里它要知道里面那个 placeholder 定成了哪个候选时，读那个 placeholder 的类型自己重算：它的决定是 node 类型的纯函数；条件是一个 placeholder 只有一个决定，类型没定全时它可以答 `Wait`。
      - 结构的位置上它按 major parent 的链来比类型，不用 coercion；候选对上时它自己把那串 view 写进所选的 term。所以三份方案担心的「少读」在这条链上不会发生；链外的 coercion 它不管。
      - 带下标而表项不提结构、`r` 里又有定不下来的 placeholder：报错可以接受。
      - 结构项里的常量会带 `coercion_args`，不必等用户声明：写一个 `case` 就带上 `HOL/Ctr_Sugar.thy` 给 `case_guard` 等声明的，`NO_MATCH` 也有。所以那条保证要收窄。
    - **会话现在的提议**（2026-12-03；concept D 当天答复同意这条规则与下面各点，是它的技术看法；完整的设计稿在 `lookup_design/DESIGN.md`，第 8 轮评审在进行、待报作者）：
      - 一条规则：所选的 term 当作「batch 在 prepare 时就已经有的正文」来读。引擎留着 batch 那次 prepare 的两张表（变量名到它的 parameter；−200 写下的类型 parameter 到 prepare 后的 parameter），读所选的 term 时接着用。
      - 由此，所选的 term 里的变量是 batch 的变量；所选的 term 里写的类型 parameter（写在常量的类型上，或写在类型是 parameter 的 `_type_constraint_` 上）是 batch 的那个 parameter，不取新实例。这就是前提乙。
      - E(C) 定义成「−200 当时若已知各个决定会写出的 batch」，kind 写的这些 parameter 留在里面；R1 的审计照此写 E(C)。
      - 前提甲：node 视图加一个只读入口（暂名 `inst: typ -> typ`），读一个用 batch 的 parameter 写的类型现在实例化成什么；读过的类型变了就再检查，备忘的 key 记下读过什么。
        - concept D 答：有了它就不需要 `var_typ`。它要读的类型只有三样：node 自己的类型、placeholder 记下的类型、每个标记的结构项上挂的 parameter。
        - 它补的一句：有的 parameter 在 prepare 时不在 batch 里，第一次出现是在某个所选的 term 里；它们第一次被读到时进同一张表，此后同名的就是同一个；在那之前 `inst` 原样交回。
      - 一个 placeholder（schematic 变量的 head）只有一个决定：最先被应用的答案成为它的决定，它的其余 node 都取这个决定；batch 里一个 node 都没有的 placeholder 在它第一次作为 node 出现处照常被检查。它的各个 node 照 prepare 原样共用类型。
      - 「所选的 term 里没有带 `coercion_args` 条目的常量」收窄成「node 的参数不落在这种常量（条目不是 `0`）所管的 operand 里」。
      - 所选的 term 里指向外层 binder 的 `Bound` 写成从该 batch 成员最外层数起的层号，不是相对某个位置的下标：这样一个决定与位置无关，引擎在每个出现处换成那里的下标。
        - concept D 答：可以，它取层号，并保证每个层号指的 binder 包住这个决定的每个出现处。它要条文写明：−200 之后、引擎读之前，没有别的 check 在成员的最外面加 binder（现在没有这样的 check）。
      - 一个 placeholder 的各个 node 共用类型，所以所选的 term 作用于参数之后的类型，要由参数的类型、它里面的变量和它写明的 parameter 决定。
        - concept D 答：它让这一条由构造成立。−200 写候选时，凡类型不由参数决定的常量（`Groups.one`、空集、没有作用满的常量），它把类型写明，其中的类型变量用属于这个 placeholder 的 parameter。
      - 所选的 term 里的 constraint 只有一种：kind 自己写的、类型是一个 parameter 的。
        - concept D 答：用户写的 constraint 它从拷贝里去掉；为了不丢意思，它在 −200 给原处与拷贝里的同一个常量各套一个类型是同一个 parameter 的 constraint，把拷贝绑到原处。
      - 所选的 term 里的常量可以不写类型（`dummyT`），引擎按声明的类型取新实例。concept D 答：要用（view 链上的常量与类型由参数决定的常量）。
      - `args ()` 给出的参数里指向外层 binder 的 `Bound` 也写成层号，与所选的 term 同一种写法；R5 里 kind 把 `args ()` 给的 `r` 与它记下的结构项比较时两边对得上。
        - concept D 答：同意。它请条文写明：这两处的值是层号，不能交给按下标理解的函数。
    - **concept D 读完设计稿后的意见**（2026-12-03 02:16 UTC，技术看法，D 区没有代码、没有跑过）。设计稿已照改；没有定的两条写在设计稿 4.9，交第 8 轮评审。
      - 设计稿新加给 kind 的四条保证它都守得住。
        - 层号指的 binder 包住该 head 的每个 node（它那边还欠一条范围规则）。
        - 所选的 term 里写明的类型只有设计稿列的三种。
        - 一个 placeholder 有几个 node 时，类型由参数、变量、写明的 parameter 决定（由构造成立）。
        - 没有无穷的链：一个 placeholder 的候选里只会出现比它先建出来的 placeholder。
      - 它要写明的一处：「不是 parameter 的类型变量取新实例」说的是 schematic 类型变量；fixed 的类型变量（`TFree`）原样留着。
        - 它从 context 取的候选是检查过的项，常量上带着 fixed 类型变量；这类候选里 free 变量上的类型它去掉，由 batch 的变量表给。
      - **没有定：concept 的一种候选违反两条留下来的保证。** 这种候选是一个常量直接作用到 node 的参数上（如 `times x y`），是被顶替的记号最常走的路。候选是哪个常量由用户的库定，kind 没法由构造避开。
        - 第一条保证：「所选的 term 作用到参数之后不以 `Cons`、`Nil` 为头」。某个 concept 把 `#` 或 `[]` 用作自己的记号后，导入它的 theory 里每个 `x # xs` 都是一个 placeholder，由类型定成 `List.Cons`。引擎生成约束时还不知道它是 `Cons`，第 2 节第 14 条的规则（尾部是等式）没有用上。
        - 第二条保证：收窄后的「node 的参数不落在带 `coercion_args` 条目的常量所管的 operand 里」。这种候选的常量若带条目，node 的参数正是它管的 operand。
        - 第二条何时碰到：stock 的 HOL 里带条目的常量都不带记号；用户给带记号的常量声明了条目（`HOL/ex/Coercion_Examples.thy` 对 `uminus`、`plus` 这样做），而某个 concept 顶替了那个记号。
        - 出路有两类。引擎容下：决定时把相应的 insertion point 改成不许插入，即把从它下来的约束改成等式；是否 sound、开销多大，没有人查过。concept 拒绝：不许顶替 `#`、`[]`，顶替带条目的常量的记号时报错。
        - concept 拒绝是用户看得见的新的拒绝，由作者定。
      - 它的 kind 怎样比类型（设计稿第 7 节的例子已照改）。
        - 比的是一对：（结构项的类型，node 的类型）对（候选记下的结构类型，候选记下的其余部分）。
        - 判一个候选「匹配」时，读到的类型里的 parameter 当作固定的；判它「还剩下」时才允许它们被实例化。
        - 只剩一个候选时当场 `Decide`，不等所选的 term 里面的 placeholder；剩两个以上才 `Wait`。
        - 最后一轮答还剩下的候选里最先的那个；最靠前的几个彼此没有先后时不 `Choose`，交 `report`。
      - 带下标而表项不提结构：报错的范围比它上次说的宽。凡 `r` 的 concept 在 −200 定不下来而候选里又有不提结构的表项，它在 −200 报错。
        - 原因：那时 `r` 必须作 node 的参数才有约束给它定型，而每个候选都得用它恰好一次。
      - 只标记不加前提的写法 `t ⟦structure: C K⟧` 被 binder 限住范围时，`K` 不在 batch 里，它的类型要等某个含它的候选被选中才开始推断，所以那些符号只能在最后一轮定。它接受这一点。
    - **第 8 轮评审的结果**（2026-12-03，`round8/JUDGE.md`）。设计稿没有通过：26 条意见，24 条成立，2 条部分成立。作者同意之前设计稿不改。
      - 评审者、辩护者、裁判都没有跑代码。会话随后在今天的原型上实跑了裁定 E.1 的文本（九段，三个求解器结果相同），结果全部与裁定的预言一致：`round8/probes/r8_probes.txt`。
      - **R1 在现行计划下就不成立**，不只是在新提议下（实测）。11.8 的第 3、4 点与其后「结果都是报错」那一句不成立。
        - 例一（只经 node 的参数）：`on_rl xs ∧ dot_mem xs n`，`on_rl :: real list ⇒ bool`，`xs` 没写类型，`n :: nat`。引擎读成 `on_rl xs ∧ mem xs (real n)`，`xs :: real list`。
        - 它的 E(C) 是 `on_rl xs ∧ mem xs n`，引擎读成 `on_rl (map real xs) ∧ mem xs n`，`xs :: nat list`。两边都读得出，没有报错。
        - 例二（每个变量都写了类型）：`dot_mem (THE zs::real list. on_rl zs) n` 读成 `mem (THE zs. on_rl zs) (real n)`；E(C) 读成 `mem (THE zs. on_rl (map real zs)) n`。
        - 原因：从上方取值的 choice step（C2、C3）取「带类型的上界之下最大的」。一个决定事后加进来一条下界，这条下界被满足，所以不报错；在 E(C) 里它一开始就在，C1 会先从下方取。
        - 11.4 让 choice step 先把 node 的 operand 类型定下、再检查 node（D15 要的正是这样），所以「决定在 choice step 之后」是常态。
        - 怎么办由作者定：第 18 条。
      - 一个 placeholder 有几个 node 时，引擎里各 node 共用一个类型，E(C) 里各处各读一遍；设计稿的保证不够（实测三段文本读法不同）。
        - 裁定的保证：各 node 的参数相同；所选的 term 的类型里没有来自新实例的类型变量。这要 concept 把候选里每个常量的类型都写明，已请 concept D 确认。
      - 「变量的 parameter」在引擎里与在 E(C) 里不是同一批。
        - placeholder 的 parameter 在引擎里算变量的，在 E(C) 里不存在。实测 `on_real (vmul (THE z. pint z) (THE z. pint z))` 因此读法不同；这也是现行原型的事。
        - 所选的 term 带进来的 type slot 与新变量，在引擎里不算，在 E(C) 里算。
        - 裁定：placeholder 的 parameter 不算变量的 parameter；应用一个决定时，把它带进来的 slot 与新变量加进去。
      - kind 写的 parameter 与引擎自己建的 parameter 共用一个名字空间，会撞名。裁定：kind 写的名字只作表的 key；`inst` 遇到表里没有的就登记一个新的 parameter。
      - 设计稿 4.9 的第一条（`Cons`、`Nil`）：引擎「事后改成不许插入」的论证不成立，而且读不出任何需要 coercion 的 list 字面量。裁判建议 concept 不顶替 `#` 与 `[]`（第 19 条）。
      - 设计稿 4.9 的第二条（带 `coercion_args` 条目的常量）：裁判建议由引擎在应用决定时比较许可（第 20 条）。
      - 其余各条是设计稿的规则与文字，会话可自决：
        - node 的参数落在「所选的 term 里找到的 node」里面时怎样写回；
        - 所选的 term 里的 placeholder 上写的类型怎样读；写在常量上的类型要与声明类型的新实例 unify；
        - 设计稿 4.8 的终止规则不成立、也不需要（靠 kind 的保证「没有无穷的链」）；
        - node 的编号不依赖决定的先后；
        - n 个 node 各读 m 个类型的开销要写明并测量。
      - 裁定的下一步：会话照裁定的 Part D 改设计稿（第 6 节第 3、4 点除外），连同第 18 到 21 条报作者；作者定了第 18 条之后重写第 6 节，只把第 6 节再评一次。
    - **concept D 对裁定的答复**（2026-12-03，技术看法，D 区没有代码、没有跑过；它的计划等作者定了再改）。
      - 「一个 placeholder 有几个 node」的保证它做得到，两半都由构造成立。
        - 参数相同：一个 placeholder 只对应文本里一处符号，它的几个 node 只来自「含它的结构项被抄走」。它请把「相同」写成「去掉用户写的类型约束与位置约束之后相同」。
        - 类型里没有新实例：它对每个 placeholder 的每个候选一律做到，规则是「−200 写下的候选里没有 schematic 类型变量、没有 `dummyT`」。
        - kind 在决定时才写的 view 链：链上每个常量的类型用 kind 自己起的 parameter 写明，名字由 placeholder 的编号、候选的编号、链上的位置定。
      - 不顶替 `#` 与 `[]`：同意。它指出两点事实（第 19 条）。
      - 带 `coercion_args` 条目的常量由引擎检查：同意。它的请求：`Decide` 冲突时也经 kind 的 `report` 报（带一个专门的 reason），因为报错里要说出用户写的符号与它被读成的常量。没有定（第 20 条）。
      - 接口上其余各条它都接受。它补的事实：造 placeholder 与插 view 是 −200 的同一个 check，只加应用、不动 binder；stage 循环再跑它一遍时不重造 placeholder。
      - R1：它那边用到「带 node 的文本读成 E(C)」的只有它当初给引擎提的那条要求；作者已确认的那一步（第 17 条）不用它。它最低需要三条（第 18 条）。
    - **设计稿的现状**（2026-12-03 08:03 UTC）。作者定了放宽 R1（第 1 节第 12 条）之后，会话照裁定的 Part D 改了设计稿，并重写了它的第 6 节。
      - 第 6 节现在的陈述：读法等于引擎读「相对于决定之前所做的选择的 E(C)」。这份 E(C) 里，每个 parameter 取最后一个决定应用完时的值，每个已决定的 node 自己的约束照那时的样子留着。
      - 与裁判提的写法有一处不同：裁判只留「已决定的应用的类型」上的一个等式；会话留的是 node 自己的全部约束。
        - 理由是一个手算的例子（没有跑过）：head 类型 `?t ⇒ ?t ⇒ ?r`，文本 `?p x n`，`n :: nat`，`x` 没写类型；C1 取 `?t := nat`；kind 定成类型是 `real ⇒ real ⇒ bool` 的常量。引擎读成 `x :: nat`，只留那个等式的 E(C) 读成 `x :: real`。
      - 第 6 节另外陈述三条不带「相对」的性质：stage 0 与 7.1 的尝试上读法就是 E(C) 的；E(C) 不需要 coercion 的文本读成 E(C)；决定不被换掉、读法不依赖书写先后。这三条正是 concept D 最低需要的。
      - 第 6 节正在再评一次（第 9 轮，`round9/`），只评这一节。结果出来之前，11.1、11.8 的文字不改。
      - 设计稿里仍标着「待作者定」的：第 19、20、21 条。
    - **第 9 轮评审的结果**（2026-12-03，`round9/JUDGE.md`；只评设计稿第 6 节与 4.5 的定义）。没有通过：20 条意见，12 条成立，8 条部分成立。没有一条要改引擎。
      - 评审各方没有跑代码。会话随后在今天的原型上实跑了裁定 Part F 的探针 1 到 9（`round9/probes/r9_probes.txt`，三个求解器相同）：1 到 8 与裁定的预言一致；9 没有重现（下面）。
      - 要作者确认的一处：第 22 条。
      - 第 6 节的陈述要改的：
        - 6.2 里说明「为什么要留 node 自己的约束」的手算例子是错的（漏了一步 forced step，那段文本上两种写法读法相同）。换成 `csame x9 i`（实跑）。
        - E(C) 要用引擎生成同一批应用时用过的 parameter 来生成，否则在一种 coercion（目标类型里有源类型里没有的类型变量）上陈述不成立（手算，没有跑）。
        - 「最后一个决定应用完的那一刻」在 final round 里指原状态，不是解出的副本。
        - 已决定的应用的结果类型上的等式是多余的，去掉。
      - 三条不带「相对」的性质要改的：
        - 「E(C) 不需要 coercion 时读成 E(C)」在设计稿现有的保证下不成立。实跑反例：`cref x9`，kind 先答 `Refine (nat ⇒ bool)` 再定成 `real ⇒ bool` 上的常量，读成 `x9 :: nat` 带一个 coercion，普通类型推断读 E(C) 是 `x9 :: real`、不带 coercion。
        - 修法：把 kind 的保证从「所选的 term 的类型是 head 的类型的实例」改成对「所选的 term 作用于参数之后怎样定型」的陈述，`Refine` 的回答也在其内；前提改成「普通类型推断读得出 E(C)」。
        - 「读法不依赖书写先后」要说成「只经由 kind 自己的次序才依赖」：concept 在两个候选都匹配时取先的那个，次序来自它自己的数据。
        - 裁判还要给 `examine_final` 加一条保证，理由是一个「final round 里只定第一个 node」的 kind 会使读法依赖书写先后。会话的探针 9 没有重现：这样的 kind 在两种顺序下都被 last check 拒绝（它在 last check 里也只答第一个）；改成一次定全部之后两种顺序读法相同。加不加这条保证，重写时再核。
      - 6.4（哪里读法不同）与 6.5（哪里报错）两小节都要重写：见第 22 条的实跑例子。
      - 审计（4.5）：只比「相对于选择的 E(C)」看不出决定之前做错的选择；要另记直接读 E(C) 的预期结果，并对着普通类型推断断言那两条不带「相对」的性质。
      - 增量求解器少一种日志项：一个已经在约束里的 parameter 在某个决定时变成变量的 parameter。
      - 裁定的下一步：会话照 D.1 到 D.11 改设计稿，再做一轮短的评审（第 10 轮）。作者已确认仍取放宽（第 22 条），所以照此进行。
      - 设计稿已照 D.1 到 D.11 改完（2026-12-03 10:00 UTC），交第 10 轮（下一条）。
        - 探针 9 补跑过了：把那个 kind 做成「类型都定下时回答全部 node，否则只定给它的第一个」之后，两种书写顺序读法不同（`xs :: real list` 对 `xs :: nat list`），与裁定的预言一致。所以给 `examine_final` 加那条保证。
    - **第 10 轮评审的结果**（2026-12-03 11:17 UTC 读到，`round10/JUDGE.md`；评的是照第 9 轮改过的第 6 节、4.5 的定义与审计、第 5 节被引用的保证）。仍没有通过：14 条意见，12 条成立，2 条部分成立。没有一条要改引擎，没有一条要作者决定。评审各方没有跑代码。
      - 4.5 的定义还漏了一类 parameter：引擎读一个所选的 term 时新建的那些（常量的实例、slot、新变量、kind 写的 parameter）。E(C) 若把它们重新建一遍，choice step 在最后一个决定之前给它们取的值就丢了，陈述不成立（手算两段文本）。修法：定义里改成一句「引擎在 E(C) 的某处建过的每个 parameter，在 E(C) 里就是那同一个」。
      - 陈述的范围要写明：它说的是由求解器读的文本；stage 0 与 7.1 的尝试读的文本，由那条不带「相对」的性质管。
      - 第 5 节「所选的 term 作用于参数之后怎样定型」那条保证，对 placeholder 说的「head 的 prepare 之后的类型」是一个光秃秃的 parameter，什么也排除不了。修法：把「head 的类型」定义清楚（placeholder 是它写下的类型）。
      - 给 `examine_final` 的那条保证没有管到 `batch ()` 的一个成员内部各部分的次序。修法：改成「不依赖引擎把 batch 交给它时的次序」。
      - 6.4「受影响的类型」那一段不成立：带类型下界的类型读法也可以不同。改成只说「差别从哪里开始」，仍然只是概要的论证。
        - 差别可以从这些地方开始：没写类型的变量；文本里没有带类型的东西从下方约束它的多态常量；目标类型里有源类型里没有的类型变量的 coercion；所选的 term 带进来的类型；一个 node 的类型把「不许 coercion 的 operand」同另一个 operand 绑在一起。从那里可以波及它们约束到的任何类型。
        - 直接读 E(C) 也可以在带 node 的文本读得出的地方报错。
        - 这些要告诉作者（裁定的 O.1：只是告知，不要他决定）。
      - 6.5 引了三处实跑来说「E(C) 读得出」，那三处实跑其实没有显示 E(C) 的读法（探针里 E(C) 是从推断的结果取的，推断报错就取不到）。要把那三段写明了的文本单独跑一遍。
      - 审计：交出的东西里要加上「引擎生成的已决定的应用」；第 1 项检查只对求解器读的文本做；第 2 项检查要有「直接读 E(C) 报错」这一种结果。
      - 裁定的下一步：先在今天的原型上跑它 Part F 的探针 1 到 9，再照 D.1 到 D.11 改，然后只对改过的文字再做一次更小的评审（一位评审者加一位裁判）。
      - 会话已实跑探针 2、4、7、9（`round10/probes/r10_probes.txt`，三个求解器相同），都与裁定的预言一致；探针 1、3、5、6、8 还没有跑。
        - 每个变量都写了类型、读法仍不同：`hh i (id n)`（`i :: int`，`n :: nat`）读成 `c2r (real_of_int i) (real_of_int (id (int n)))`，直接读 E(C) 是 `c2r (real_of_int i) (real (id n))`。
        - 带 node 的文本读得出、直接读 E(C) 报错：`x = q ∧ hq x r`（`q :: rat`，`r :: real`，`hq` 定成 `=`）读成 `complex_of_real x = complex_of_rat q ∧ x = r`；E(C) `x = q ∧ x = r` 报 E4。
        - 第 9 轮探针 5、6、7 的 E(C) 单独读都读得出（那三段带 node 的文本是报错）。
      - 现状（2026-12-03 11:20 UTC）：设计稿已照 D.1 到 D.11 改完；对改过的文字的小评审（第 11 轮，`round11/`）在进行。
      - 探针 1、3、5、6、8 由一个后台 agent 跑完（任务书 `round10/probes/BRIEF_remaining.md`，theory `R10_Probes_B.thy`，结果 `r10_probes_b.txt`；三个求解器相同；会话没有重跑）。
        - 3、5、8 与裁定的预言一致。8 说的是：一个「只定它在 `batch ()` 里从左到右遇到的第一个自己的 node」的 kind，不看给它的 node 列表的次序，两种书写顺序读法仍不同。
        - 1 与 6 照原样写时不是由求解器读的：7.1 的尝试没有失败，读出来的 term 类型不对（`Term.type_of` 不通过）。在文本里加一段需要 coercion 的合取项、使尝试失败之后，求解器读出的与预言一致。
        - 原因（agent 读代码所得，没有另行验证）：原型的尝试应用一个决定时，只把所选的 term 的类型同 node 的类型 unify，不看所选的 term 的内部。对现行 11.2 许可的所选的 term（自身类型完整的闭项）这没有差别；这两个探针的 kind 给的是内部类型还没定的 term，是照设计稿的读法写的。
        - 这印证了设计稿 4.7 的那一条：stage 0 与尝试也要走一遍所选的 term 的应用。在那之前，原型上不能用「内部类型没定」的所选的 term 来测尝试。
        - 探针 1 里直接读 E(C) 的那一半：今天的 E(C) 写出函数把所选的 term 的类型全换成 `dummyT`，丢了 kind 写的 parameter，读出来与预言不同；把那个类型作为 constraint 放回去之后与预言一致。
      - concept D 确认（它的话）：它每个候选里每个常量的类型都写明，类型自带的候选也一样（把声明里的 schematic 类型变量换成属于该 placeholder、该候选的 parameter），所以「一个 placeholder 有几个 node」那条保证它守得住。它同意「head 的类型」对 placeholder 指它写在上面的类型，也同意 `examine_final` 的新保证。
    - **第 11 轮评审的结果**（2026-12-03 12:14 UTC 读到，`round11/JUDGE.md`；一位评审者、一份辩护、一位裁判，评的是第 10 轮之后改过的文字）。**通过**：裁定说第 6 节连同它所依据的部分，在照它 Part D 的措辞改过之后通过，不需要再评一轮。三条意见都成立，都是措辞；没有一条要改引擎，没有一条要作者决定。
      - 裁定里的例子，会话实跑了探针 1 到 4（`round11/probes/r11_probes.txt`，三个求解器相同），连同对照组全部与预言一致。探针 5 没有跑。
      - 意见一：「差别从哪里开始」的第三处说窄了。不只是「node 的类型把不许 coercion 的 operand 同另一个 operand 绑在一起」，而是：head 在某个 operand 不许 coercion，而 head 声明的类型在那里不是「只出现这一次、sort 是 `{}` 或 `type` 的类型变量」。
        - 实跑的三种（每个变量都写了类型）：那里是固定的类型，`hint1 (id n)`，`hint1 :: int ⇒ bool`，读成 `pint (id (int n))`，直接读 E(C) 是 `pint (int (id n))`；那里的 sort 带 type class，`hs (id n)`，同上；那里的类型变量与结果共用，`app2 (hr g) n`，读成 `app2 (λx. id g (int x)) n`，E(C) 读成 `app2 (id (λx. g (int x))) n`。
        - 对照组：那里是只出现一次的类型变量时，或 head 没有条目时，读法与 E(C) 相同。
        - dot_syntax 的 carrier 在它不许 coercion 的每个 operand 上都是这样一个类型变量，concept 的 placeholder 没有条目，所以今天没有使用方碰到。
      - 意见二：placeholder 自己写的类型里不能有「不是 parameter 的 schematic 类型变量」：Pure 的 prepare 把它当固定的，设计稿的规则 2 却把它换成新 parameter，两边读法不同。加一句保证。
      - 意见三：审计要交出的东西里，要加上「读出这段文本、或以它的报错告终的那次推断」的 node 表（stage 0、尝试、求解器都算，应用失败的决定也算）。
      - 设计稿已照 Part D 改完。第 6 节的评审（第 9 到 11 轮）到此结束。
      - **设计稿现在还差的**：作者对第 20、21 条的决定；concept D 提的两点（某个候选不用某个参数；`report` 不报错时留下没定的 node）；然后把整个接口改动报作者批准，批准之后才写进第 11 节、才在原型里实现。
    - **concept D 当天稍后提的三点**（2026-12-03 08:04 UTC 之前收到；技术看法；第 9 轮评完再处理）。
      - **没有定：「某个候选不用某个参数」引擎容不容得下。** 它那边重推规则的小组（裁定在 MLML 的 `ai-artifacts/concept_D_notation_rewrite_team_2026-12-03/RULING_R.md`，3.3 的 E1 (b) 是它对宿主引擎的十四条要求）查出：上面记的「`r` 的 concept 在 −200 定不下来而候选里有不提结构的表项时，它在 −200 报错」不是 concept 自己的规则。
        - concept 要的是引擎容得下「某个候选不用某个前导的拷贝」：有几个来源时每个候选只用自己的那一个；表项不提结构的候选不用 `r`。
        - 引擎现在要求每个参数恰好用一次（第 2 节第 19 条）。引擎若容不下，那个报错就是新的用户可见的限制，要由作者定。
      - 设计稿第 7 节里「final round 里取还剩下的候选中最先的那个」已照第 5 条改成「不回答，交 `report`」。
      - **没有定：`report` 不报错地返回时，引擎把没定的 node 原样留在输出里**（concept D 2026-12-03 10:38 UTC 之前提的对宿主的要求，它的计划 6.7 的 E1 (d)）。
        - 用处：有一种读入只问「类型对不对得上」，不要读出来的项（它的 `concept_instance` 用 `can (Syntax.check_terms ctxt) …` 试类型线索）。对这种读入，「类型未定」不算读不通。
        - 它的做法：给一个函数把 context 换成这种读入用的；在里面，它的 `report` 对「还剩着候选的没定 placeholder」不报错地返回。普通的读入里 `report` 照旧报错。
        - 这与现行的 11.5 第 5 条不合：那里说每个答案都是 `Wait` 的 final round 以 `Undecided` 调用 `report` 告终，开着 coercion 时没有 node 会未决地离开 −100。设计稿 4.5 也说 E(C) 里没有 node。
        - 接口定稿时处理。
      - 两处新事实：placeholder 的类型里，结构那一位的新类型变量带 sort `concept`（各候选在那一位都是 concept 类型时），别的新变量是空 sort；带下标按类型读、结构的类型还不知道时，placeholder 一开始就列出每个拥有该类型的 concept 的候选。

尚未实测的：
10. 「theory 头部的 `options` 只对本 theory 生效」在 Isa-REPL 下未测（在 Isabelle-MCP 下已实测成立）。过渡步骤 TR1 靠它，所以必须在 TR1 之前测。

到时要报给作者的：
11. dot_syntax 已获批的开销（11.1）：原型实测若超过，报给作者（他也是 dot_syntax 的所有者）。

别的会话托付的（concept D；第 12、13 条 2026-12-01，第 17 条 2026-12-03）：
12. 引擎进补丁之前（阶段 1），把 concept D 的一步规格裁定里列出的文本对着引擎跑一遍，或让 concept D 来跑。
    - 文本清单在 MLML 的 `ai-artifacts/concept_D_step_design_team_2026-11-30/round4/SAFETY_RULING.md` 第 (5) 部分第 3 项：十段文本加一个 batch、另八段文本、`H = M ∧ units (if b then H else G) = {}` 的两种顺序、它的 76 行测试。
    - 背景：concept 在 stage −200 的那一步单独对一个参数做普通类型推断来给它归类；它已改成不让这个推断把 concept 类型给一个「类型推断之前类型未知」的 term。改之前，有的文本引擎单独读得出、加上那一步却报错。
13. 7.1 的那个导出（普通类型推断的 walk，冲突时的动作作为参数）concept D 也想用，好让它那一步的单独推断失败时不构造报错文本。已答复：这个导出是引擎自己要用的，随引擎进补丁而存在；名字由作者定。
17. **concept 在 −200 的那一步「读复合的参数」的现行做法对引擎的前提**（concept D 2026-12-03 03:22 UTC 之后知会）。那一步对一个复合的参数（如 `monoid.Units (id G)`、`if b then G else G'`）本身做一次普通类型推断来给它归类。
    - 作者已确认那一条。他对会话 concept D 说的话（会话在它的转录里核过）：2026-12-02 10:22 UTC「run an Opus agent to verify 若通过，我确认」；2026-12-03 03:22 UTC「我的指令很明确。如果 the verification 通过了，就视为我给了确认。」。concept D 报告验证在 2026-12-02 通过；会话没有自己核这个结果。
    - 现行的做法在 MLML 的 `ai-artifacts/concept_D_step_design_team_2026-11-30/round6/DESIGN_v4.md`（第 2、3 部分）与 `round6/OPTIMIZE_v4.md`；模型与测试在 `round6/model_v5/`。
    - 它调 `Type_Infer_Context.prepare` 与 `Type_Infer_Context.infer_types`，要这两个入口保持现在的行为。这已是本计划的条文（第 0 节、7.1、11.2）。
    - **引擎进补丁之前要做的**：在引擎上重跑 `round6/model_v5/` 里带原型的那些 theory（清单在 DESIGN_v4 第 8 部分第 3、4 条与 OPTIMIZE_v4 第 5 部分）。它说「带不带那一条，引擎读得出的文本读法相同」是在原型的五稿上实测的，没有证明。
    - **node 的接口定稿之后要做的**：它把 deferred node 当作「类型留待以后决定的子项」，在它的拷贝里把 node 的结果类型固定住（DESIGN_v4 3.17）；这一条要对着定稿的接口重看。
      - 会话已提醒它：照第 16 条的提议，一个决定还会把所选的 term 里写的 batch 变量与 parameter 的类型同 node 的类型连起来，这些连接在 node 未定时的 prepare 结果里看不到。
    - 它的前提写在 DESIGN_v4 2.5，记作 (E0) 到 (E4)。会话核过两条并告诉了它；它当天答复两条都接受（它的技术看法），记进它的计划 12.1。
      - (E0)「引擎照 `prepare` 准备好的 batch 来解，不把 `prepare` 没有连起来的两个类型连起来」：照现行的 11.2 成立；照第 16 条的提议要重看（上一条）。
        - 它答：接口定稿后，它那一步里「外面管得着的类型」加一类：这一批的 placeholder 的候选里写着的变量与 parameter。这些是它自己在 −200 写的，不需要引擎给什么。它等会话的条文，现在不改。
      - (E2)「coercion 只插在参数位置与 constraint 和它的 term 之间，不插在 abstraction 的 body 上」：照字面对本引擎不成立。7.3 的四种 insertion point 里，abstraction 的 body（binder 规则）与 operator（F7）不在它列的两种之内。
        - 它答：它的纸面论证（Theorem 2）因此对本引擎不算成立；它要把 (E2) 改写成 7.3 的四种，并对这两种各补论证，时点是引擎进补丁之前（与上面的重跑同一个时点）。实测不受影响。
      - (E1)、(E3)、(E4) 会话还没有对着第 8 节的性质逐条核；重跑 `model_v5` 时一并核。
    - 丢类型参数的 view 在原版 coercion 下的那一族读法（带那一条读成更一般的类型，原型带不带都这样读）随那一条一起被作者接受。

## 4. 原版的问题

### 4.1 原版怎样工作

- coercion 检查是 stage −100 的 term check，`coercion_enabled` 为真时生效。`HOL/Real.thy:934` 打开它，所以 `Complex_Main` 之上的每个 theory 都开着。
- 同一 stage 的检查循环运行直到 batch 不再变化。原版用 `term_check` 登记，所以开着 coercion 时每个 batch 都跑两遍，第二遍跑在自己的输出上（实测）。
- 第一算法：先走 operator，再走 operand，然后才 unify；冲突时先试把 operator 转成函数，再用当时已知的类型给 operand 插 coercion。
- 第二算法：在每个 operand 处收集一个 subtype constraint，化简，在图上求解（下界的上确界，再上界的下确界，交替），最后插 coercion。
- parser 把 `λH :: T. b` 编码成：一个类型为 `T ⇒ dummy` 的 written constraint，包着一个 position constraint，包着 `Abs (H, dummy, b)`。type slot 是空的。

### 4.2 失败现象（全部实测）

- **带类型的 binder**：`∀H :: 'a grp. x ∈ units H ∧ is_grp H` 报错。
  - 登记了 `fun` 的 map function 时（`Complex_Main` 上都登记了），`∀H :: 'a grp. units H = {} ⟶ H = G` 悄悄读成 `∀x. units (g2m x) = {} ⟶ g2m x = g2m G`：命题更弱，bound 变量的名字也丢了。
  - 数值类型同样：`∀n::nat. sqrt n ≤ n - 1` 读成 `∀x. sqrt (real x) ≤ real x - 1`。
- **没写类型的变量**依赖书写先后：`x ∈ units G ∧ is_grp G` 报错，对调后读得出；`sqrt x = 2 ∧ x ≤ card A` 里 `x` 是 `real`，对调后是 `nat`。
- **多态常量的一个类型变量出现在两个参数位置**：`M = G` 读成 `M = g2m G`，`G = M` 报错；`if`、`id` 同样。
- **容器内部**需要 map function：`map units [G]` 在 `Main` 上报错。
- **悄悄读成更弱的命题**：类型来自外部的 binder（`∀H∈S`、`let`、`map (λH. …) Gs`、作为参数的 λ、β-redex）按第一次使用定类型，然后整个 abstraction 被转换。
- **batch 里一个命题破坏另一个**：`units (id G) = {}` 与 `inverse n = z` 同批时报「No type arity nat :: inverse」。
- **写在没声明变量上的类型被违背**：`(k::int) < length xs ⟹ xs ! k = y` 读成 `k :: nat`、`int k < int (length xs)`。
- **声明类型会改变含义**：`0 < sqrt (n div 2) ∧ P_int n` 没声明 `n` 时读成实数除法 `real n / 2`，声明 `n :: int` 后读成整数除法。
- 根因：第一算法在第一次冲突处就决定；每一个悄悄读错都是第一算法的成功结果，到不了第二算法。

### 4.3 源码里另外查出的缺陷

1. 回退的单位是整个 batch：任何一处 `COERCION_GEN_ERROR` 把所有 term 都送进第二算法。
2. 第二算法拒绝两个不同的带类型参数的 type constructor（在它的 weak unification 预检里就拒绝）。
3. 两个带类型参数的 type constructor 之间、按走的方向没有 coercion 时，第一算法直接报错，不回退。
4. 第二算法不能把 operator 转成函数。
5. 第二算法的下界一轮忽略还是 parameter 的下界，上界一轮给下方还有未赋值 parameter 的 parameter 赋值；于是 coercion 落进多态常量内部（`on_big (id (s2b H))`），声明推断出的类型会改变读法。
6. 第二算法按 key 的顺序逐个赋值，而 key 的顺序跟着文本走。
7. 每对 type constructor 只能有一个 coercion；后登记的悄悄替换先登记的（`emeasure` 替换 `measure`）。
8. 推导出的 coercion 在登记时取第一条不可约路径，结果依赖登记顺序。
9. theory merge 用 `Graph.merge` 合并 coercion graph，不做传递闭包；跨两个 parent 的路径没有推导出的 coercion（实测）。
10. 实例化一个 coercion 时只匹配它的源类型：sort 被忽略，只出现在目标里的类型变量保持 schematic。
11. 插入的 λ 形 coercion 以 redex 的形式应用；default 模式会 β-规范化，pattern 模式保留（实测）。
12. 局部插入 coercion 之后，第一算法把被转换的 operand 再走一遍。
13. 报错文本指向后出现的那一处；第二算法的文本说的是算法内部的步骤。
14. 没有办法看到插了哪些 coercion；`print_coercions` 不显示 variance 和 `coercion_args` 表。
15. 手册只写了不带类型参数的 type constructor 之间的 `coercion`。
16. parser 靠逐棵做类型检查来在多棵 parse tree 之间选择，所以 coercion 检查拒绝什么会决定读哪棵树（实测）。
17. 普通类型推断在第一次冲突处就构造并排版报错文本；把它当作「先试一遍」来调用并不便宜。
18. 在 theory 里，parser 给 mixfix 常量的 head 包了 position constraint（第 0 节），原版把这个 constraint 当成可以插 coercion 的位置：运算符的第一个操作数需要 coercion 时，它经 `fun` 的 map function 把运算符本身转换掉（在 `HOL/ex/Coercion_Examples.thy` 上实测）。
    - `True = (1::nat)` 读成 `((λuu. uu) ∘ (=) ∘ nat_of_bool) True 1`。从 ML 字符串读同一段文本得到 `nat_of_bool True = 1`，因为那里分隔符的位置不被报告，没有这个 constraint。
    - `Complex_Main` 的 `fun` 的 map function 能 β 化简，default 模式下结果与插在操作数上相同，所以平时看不出来。
    - 给 mixfix 常量声明的 `coercion_args` 因此被绕过：声明 `coercion_args uminus -` 与 `coercion_args plus + +` 之后，`- (n + m)` 仍读成 `((λuu. uu) ∘ uminus ∘ int) (n + m)`。
19. 声明 coercion 时推导路径上的复合 coercion（`transitive_coercion`），把路径上各 coercion 的类型变量按名字混同（实测）。
    - 例：`v1 :: ('a, 'b) t1 ⇒ (nat, 'b) t0` 与 `v2 :: ('a, 'b) t2 ⇒ ('a, nat) t1`。推导出的是 `(_, nat) t2 <: (nat, nat) t0`，源的第二个参数被压成了 `nat`；正确的是 `('a, 'b) t2 <: (nat, nat) t0`。
    - 于是 `on0 x`（`on0 :: ('a, 'b) t0 ⇒ bool`，`x :: (nat, int) t2`）报错，虽然 `on0 (v1 (v2 x))` 类型正确。
    - `w1 :: ('a, 'b) u1 ⇒ ('a, 'b list) u0` 之后再声明 `w2 :: ('a, 'b) u2 ⇒ ('a, 'b list) u1`，声明本身以「Occurs check!」失败。

## 5. feature 的形态

- 仓库 `contrib/coercion`（GitHub `xqyww123/coercion`，public），release line `Isabelle2026`，分支 `Isabelle2026/coercion`，base 是 `Isabelle2026/global_form`。
  - 这个 base 上 `src/Tools/subtyping.ML`、`src/Pure/type_infer_context.ML`、`src/Pure/type_infer.ML`、`src/Pure/Syntax/syntax_phases.ML` 与官方发行版逐字节相同。
  - dot_syntax 以后把 base 改成本 feature；concept 的记号向本 feature 登记。
- **新引擎**在新文件 `src/Tools/coercion_inference.ML`，由 `HOL.thy` 在 `subtyping.ML` 之后加载。stage −100 的检查移到这里。
- **coercion 的数据**（表、图、map function、`coercion_args`）和 attribute 留在 `subtyping.ML`，不变；两种推断读同一份数据。
  - 过渡期间 `subtyping.ML` 里原版推断的代码不编辑，只导出内部函数；过渡结束时删除原版推断。
- **Pure**（`type_infer_context.ML`）得到：node kind 的登记表、能处理 node 的推断、以及一个导出——普通类型推断在已 prepare 的 batch 上的那一遍 walk，冲突时的动作作为参数。`infer_types` 的行为和报错不变。
- **开关** `coercion_legacy` 只是过渡期的工具。

## 6. 用户能声明什么

- attribute `coercion`、`coercion_delete`、`coercion_map`、`coercion_args`、`coercion_enabled` 的语法和检查都不变。声明时不新增任何检查。
- **`coercion f`**，`f :: C(σs) ⇒ D(τs)`，`C ≠ D`：`C`、`D` 可以带类型参数；`D` 可以是 `fun`；`f` 可以是闭的 λ-term；`σs` 可以是 pattern。新引擎对所有这些用同一套规则。
- **每对 head 一个 coercion**，同今天：后登记的替换先登记的。
- **实例化**：每次使用时，新引擎把一个 coercion 的类型里**所有**类型变量换成保留 sort 的新 parameter；只出现在目标里的类型变量由上下文推出。
- **没有声明的 coercion、但有声明的 coercion 连成路径的两个 head**：F3 沿第一条不可约路径一步一步走，路径上每个声明的 coercion 各取自己的一个新实例，中间各类型的参数是新 parameter；插入时把它们按路径复合。
  - 「不可约路径」在封闭的 coercion graph 上取（`Graph.irreducible_paths`）：它的每一步都是一个声明的 coercion。
  - 走一步之后剩下的是一条普通的 constraint，仍由 F3 处理：它的两个 head 有声明的 coercion 就用那一个，否则再走这两个 head 的第一条不可约路径的第一步（它就是原来那条路径余下部分的第一步）。
    - 所以一对 head 用哪个 coercion 只由这对 head 和当前的声明决定，与声明的先后无关。
    - 例（实测）：`c1 :: k1 ⇒ k0`、`c2 :: k2 ⇒ k1`、`c3 :: k3 ⇒ k2`，之后又声明 `d :: k2 ⇒ k0`。`on_k0 z3`（`z3 :: k3`）新引擎读成 `on_k0 (d (c3 z3))`；原版读成 `on_k0 (c1 (c2 (c3 z3)))`，因为它在声明 `c3` 时就把 `k3` 到 `k0` 的复合定下了。
  - 新引擎不用原版在声明时推导出的表项：原版把路径上各 coercion 的类型变量按名字混同了（4.3 第 19 条）。
  - theory merge 之后才连成的路径同样处理；原版在那里没有表项（4.3 第 9 条）。原版的数据和 merge 不改。
  - 补丁修正原版的 `transitive_coercion`（复合之前把各 coercion 的类型变量改名分开）：不修的话有的声明本身就失败。这个修正只把报错变成读得出。
- **按 context 推导并缓存**：封闭的 coercion graph；每对 head 的第一条不可约路径；一组 head 之上的最小 head、之下的最大 head（按 sort）。
- **`coercion_map`** 不变：一个 type constructor 各参数的 variance 来自它的 map function；没有 map function 时每个参数都是 invariant。
- **`coercion_args`** 不变：禁止位置上的 operand constraint 是等式。
- 新选项：`coercion_trace`；过渡期间还有 `coercion_legacy`、`coercion_census`。

## 7. 新引擎的推断

stage −100 的检查收到 batch `ts`。`coercion_enabled` 为假时什么都不做，同今天。

### 7.1 先做普通类型推断

- **只 prepare 一次**：`Type_Infer_Context.prepare ctxt ts`。prepare 好的 batch 同时用于下面的尝试和 7.2。
- **尝试**：在 prepare 好的 batch 上跑普通类型推断的那一遍 walk，用它**不构造报错文本**的形式：第一次冲突时只抛一个不带文本的失败。
  - 有活动的 node kind 时，尝试用的是第 11.3 节能处理 node 的推断（同样不构造报错文本），完整运行：它的 examination、final round、以及 final round 启动的 learning run 都包括；尝试结束时仍未决定的 node 算失败，不算错误。
- **成功**：`Type_Infer.finish` 之后返回这一遍 walk 的结果。成功时走的是与 `infer_types` 相同的代码，所以结果就是它的结果。
- **失败**：在同一份 prepare 好的 batch 上进入 7.2 的步骤 2。尝试留下的只有 final round 答案的备忘（11.5），别的都不留。
- **怎样实现**：`type_infer_context.ML` 导出那一遍 walk，冲突时的动作作为参数。`infer_types` 就是 prepare、带今天的报错构造的那一遍 walk、`Type_Infer.finish`。
- **为什么不管需要 coercion 的 batch 占多大比例都保留这一步**：
  - 它使性质 P2 按构造成立；
  - 不需要 coercion 的 batch 只花一遍 walk；
  - 有 node kind 时，它使开着 coercion 的读法按构造等于关着 coercion 的读法；
  - 在需要 coercion、且没有活动 kind 的 node 的 batch 上，它最多花「走到第一次冲突为止」的一遍 walk，不重做 prepare，不构造报错文本。
  - 有 node 时它还包括 11.3 的 examination 与 final round（连同它们的 learning run）；备忘（11.5）使求解器不必重做这些。
- stage 循环对本检查的第二次调用不花代价：检查认得自己的输出（10.2）。

### 7.2 准备

1. 7.1 那份 prepare 好的 batch：每个 `dummy` 是一个新 parameter；每个 free 和 schematic 变量在整个 batch 里共用一个 parameter；每个常量是它声明类型的一个新实例。
2. **声明的类型是等式**：由 7.3 表里「已声明的变量」那一行实现，不另走一遍。
   - 写在这样的变量某次出现上的类型仍是 coercion 的目标：`fixes n :: nat` 时 `(n :: real)` 读成 `real n`。

   2b. **写在没有声明类型的变量上的类型**。带着作用域里的 binder 走一遍。
   - 范围：每个没有声明类型的 free 或 schematic 变量，以及每个**不由 binder 定类型**的 abstraction。
     - 一个 abstraction 由 binder 定类型，是指：有一个 written constraint 包着它（直接地，或隔着类型是 parameter 或「两个 parameter 之间的函数类型」的 constraint），其类型是定义域不是 parameter 的函数类型。
   - 对每个这样的变量收集它各次出现上所写的类型：每个 written constraint 的类型 `W`（`W` 不是 parameter），只要去掉类型为 parameter 的 constraint 之后，它的 operand 就是这个变量（或那个 abstraction 的 `Bound`）。
   - **相同的所写类型合并**（作为 prepare 之后的类型相等）。只剩一个时，把变量的 parameter（或 abstraction 的 type slot）与它 unify；不做试探。
   - 有几个不同的 `W1, …, Wd` 时，候选是这样的 `Wi`：对每个 `j ≠ i`，在一个试探状态上对 `Wi <: Wj` 运行 forced step 不冲突。把 parameter 与每个候选 unify。
     - 没有候选，或候选之间不能 unify：报错 E0，指出其中两个所写的类型。
   - 所以有几个不同的所写类型时，变量取其中最小的那个（只有从它出发，每个写了类型的出现才都能经 coercion 到达）；其余的在各自的出现处是转换，因为每个 written constraint 仍是 coercion 的目标（7.3）。
     - 例：`(n::nat) > 0 ⟹ ln (n::real) > 0` 读成 `n :: nat`、`ln (real n)`。
   - 含 parameter 的所写类型按类型 unify：`(xs :: _ list)` 与 `(xs :: real list)` 得 `real list`。
   - ML 里构造的 `Free ("x", T)`（没有声明类型）prepare 成 `C[T](Free x)`；解析出来的 `(x :: T)` 是 `C[T](C[?pos](Free x))`。两者都使 `x` 的类型是 `T`。
3. **记录**：每个 parameter 代表什么——一个 free 变量、一个 bound 变量（按名字）、某处应用里一个常量的实例、一个应用的结果、一个 deferred node 的类型。报错和 `coercion_trace` 用它。

### 7.3 生成约束

对每个 prepare 好的 term 走一遍，带着作用域里各 binder 的类型。
顺序（**walk order**）：batch 里的 term 按次序；term 内部 operator 先于 operand，从左到右。第 11 节按这个顺序传递 node。

- 等式当场用带 sort 的 unification 解掉（原版的 `strong_unify`）；失败是 E0。
- subtype constraint 连同它的**来源**一起收集：insertion point，以及在类型内部的位置（分解步会延伸它）。
- 这一遍 walk 不做任何决定；它遇到等式的先后不影响结果，因为 most general unifier 在重命名意义下唯一。
- **insertion point 用 marker 表示**（实现上的选择）：在引擎的工作 batch 里，每个 insertion point 是一个 marker 的应用。marker 是保留的 free 变量 `_coercion_point_i`，类型 `S ⇒ T`，即该处 subtype constraint 的两侧。
  - marker 随它的子项移动；插入阶段把每个 marker 换成它的 coercion 或者去掉；任何 node kind 都看不到 marker。

| term | 它的类型 | 生成什么 |
|---|---|---|
| `Const`、`Free`、`Var` | prepare 后的类型 | 无（被活动的 node kind 认出的 head 记录下来） |
| `Bound i` | 它的 binder 的 type slot | 无 |
| `Abs (x, S, b)` | `S ⇒ B`，`B` 是 `b` 的类型 | 自身不生成 |
| `C $ u`，`C = _type_constraint_ :: A ⇒ A`，`u` 是已声明类型的 free 或 schematic 变量（`prepare` 把声明的类型放在直接包着它的这个 constraint 上） | `A` | 等式 `type(u) = A` |
| `C $ u`，`C = _type_constraint_ :: A ⇒ A`，`A` 是 parameter | `A` | 等式 `type(u) = A` |
| 同上，`A = A1 ⇒ A2` 且 `A1`、`A2` 都是 parameter，`u` 是 abstraction（直接地，或隔着这两行的 constraint） | `A` | 等式 `type(u) = A` |
| 同上，`A = A1 ⇒ A2` 不属于上一行，`u` 是 abstraction `Abs (x, S, b)`（直接地，或隔着上两行的 constraint） | `A` | **binder 规则**：等式 `S = A1`；`A2` 是 parameter 时等式 `type(b) = A2`，否则 subtype `type(b) <: A2`，insertion point 是「该 abstraction 的 body」。夹在中间的那些 constraint 不按自己的行生成；它们各自的类型与 `A`（abstraction 在插入之后的类型）unify |
| 同上，其余的 `A` | `A` | subtype `type(u) <: A`，insertion point 是「`C` 的 operand」。写在一个 term 上的类型是 coercion 的目标 |
| `t $ u`（不是 constraint） | 新的 `?r` | **operator**：coercion graph 没有指向 `fun` 的边时，等式 `type(t) = ?d ⇒ ?r`；否则是 `(type(t), ?d, ?r)` 上的 operator obligation。**operand**：该处允许 coercion 时 subtype `type(u) <: ?d`，insertion point 是「这个应用的 operand」；否则是等式 |

说明：
- 表里凡写 subtype 的地方，在禁止 coercion 的位置都改成等式。
- 是否允许 coercion 按位置决定：batch 里每个 term 的顶层允许；应用的 operator、abstraction 的 body、constraint 的 operand 沿用它们自己所在位置的许可。
- 应用的 operand 的许可由原版的 `update_coerce_arg` 给出，不变：head（去掉 constraint 之后）是带 `coercion_args` 条目的常量时，第 n 个参数按条目的第 n 项（`+` 允许，`-` 禁止，`0` 沿用所在位置的许可）；否则（没有条目、参数超出条目、或 head 不是 `Const`）沿用所在位置的许可。
  - 所以 pattern 内部（`case_cons`、`NO_MATCH`）不会落下 coercion，head 是 free 或 schematic 变量时也一样。
- 生成阶段不认任何常量的名字：`Cons` 的尾部同别的 operand 一样（第 2 节第 14 条）。
- operator obligation：`type(t)` 不是 parameter 时当场由 F7 解决（所以每个常量都在生成时解决），否则等待。
- binder 规则对 `λH :: 'a grp. b`、带类型的 `case` pattern、`((λH. b) :: 'a grp ⇒ _)` 一视同仁：binder 上写的类型是等式，同声明的变量。
  - 外层所写类型与 abstraction 之间如果还隔着一个 written constraint，规则到此为止：`((λH :: 'a mon. b) :: 'a grp ⇒ bool)` 里，内层的定 type slot，外层的是普通的目标。
- 带类型的 `case` pattern 把类型带了两次（`case_abs` 里的 binder 上，`case_elem` 里的 pattern 上），两处都禁止 coercion，都成为等式。
- `(x :: _ ⇒ _)` 包着非 abstraction 时属于「其余的 `A`」一行：是 coercion 的目标；`x` 没有声明类型时，步骤 2b 使 `x` 成为函数。
- **insertion point 一共四种**：允许 coercion 的 operand；written constraint 的 operand；所写函数类型的值域不是 parameter 时，其下 abstraction 的 body；类型得到非 `fun` 的 head 的 operator（F7）。

### 7.4 防护

- **个数**：F3、F5 和 choice step 创建的 parameter 个数超过 `bound × N` 时，推断以 E6 停止。
  - `bound` = prepare 好的 batch 里类型的最大深度 + (H + 1) × 登记的 coercion 的类型的最大深度；N 是 prepare 好的 batch 里 type constructor 与 parameter 的个数。
  - 在 fit trial 里、步骤 2b 的试探里、final round 的副本里触发也一样：那里的 E6 不算「不 fit」，它终止整个推断。
- 没有预检，没有深度防护（第 14 节）。没写类型的自应用（`f f`）就在这里以 E6 告终。

### 7.5 forced step

用 worklist，反复应用直到没有一条适用。每一条做的都是每种读法必须做的事，所以应用的先后不改变到达的状态（在新 parameter 的名字意义下）。

**worklist 重新检查什么**：parameter `?y` 被赋值为类型 `T` 之后，只把此后可能有 forced step 适用的 constraint 放回 worklist：
- `?y` 的 constraint 里另一侧带 head 或是固定类型变量的；
- 到另一个 parameter 的 constraint，只在 F5 可能触发的方向上（没有边指向 `T` 的 head 时的 `?q <: ?y`；没有边从它出去时的 `?y <: ?p`）；
- `T` 是固定类型变量或 parameter 时，`?y` 的全部 constraint；
- `?y` 上的 operator obligation。
- deferred node 不在 worklist 上：给 `?y` 赋值的那一项日志，使类型里含 `?y` 的 node 在下一个不动点被拿来检查（7.6、11.4）。
- 这里「`?y` 的 constraint」指 `?y` 是其一侧的 constraint（那一侧按当前的 substitution 读出来就是 `?y`）。`?y` 只出现在某一侧的类型内部时，给它赋值不会使任何 forced step 变得适用，这样的 constraint 不放回。
- 决定放回哪些，要把 `?y` 的每条 constraint 看一眼（另一侧现在是什么）；放回去的才再走 forced step。「看一眼」的花费与 `?y` 的 constraint 条数成正比，见 P11。
- 应用的先后不改变到达的状态，但会改变先碰到哪一个冲突，从而改变报错的文本。
  - forced step 碰到不止一处冲突时，报错的类别也会随之改变（P4 没有承诺几个错误里报哪一个）。所以 T14 (c) 的两种模式共用 forced step 的代码。
  - 例（实测，stand-in `on_natgrp :: nat grp ⇒ bool`、`on_real :: real ⇒ bool`、`on_realmon :: real mon ⇒ bool`，`y` 没写类型）：`on_natgrp y ∧ on_real y ∧ on_realmon y`。
    - `y` 取 `nat grp` 之后有两处冲突：到 `real` 没有 coercion（E1）；经 `g2m` 到 `real mon` 时 `nat` 与 `real` 冲突（E0）。
    - 原型的参考版本报 E0，快版本报 E1；把后两个合取项对调，两个版本报的类别也对调。
  - fit trial 里的冲突只决定 fit 与否；一轮 choice step 的报错类别按 7.6 定，不依赖这个先后。

各条：
- **F1** `T <: T`：去掉。
- **F2** head 相同，`C(As) <: C(Bs)`：按 `C` 的 map function 的 variance 分解。covariant 得 `Ai <: Bi`；contravariant 得 `Bi <: Ai`；invariant 得 `Ai = Bi`；invariant 到固定类型 `V` 得 `Ai = Bi = V`；没有 map function 时全部 invariant。
- **F3** head 不同，`C(As) <: D(Bs)`：coercion graph 里没有从 `C` 到 `D` 的边则 E1。
  - `(C, D)` 有声明的 coercion `c :: C(Ts) ⇒ D(Us)` 时：θ 是它全部类型变量的一个新实例（保留 sort）。把这个 constraint 换成 `C(As) <: C(Tsθ)` 和 `D(Usθ) <: D(Bs)`，并在它的来源处记下 `(c, θ)`。
  - 否则取第一条不可约路径的第一步 `C → P`（第 6 节），它的 coercion 是声明的 `c :: C(Ts) ⇒ P(Us)`：换成 `C(As) <: C(Tsθ)` 和 `P(Usθ) <: D(Bs)`，记下 `(c, θ)`；后一条是普通的 constraint，再由 F3 处理（`P`、`D` 有声明的 coercion 就用它，否则接着走）。
- **F4** 固定类型变量（`TFree`，或不是 parameter 的 `TVar`）对 parameter：unify，带 sort 检查；对任何别的不相同的东西：E0。没有 coercion 以类型变量为起点或终点。
- **F5** `?x <: D(Bs)` 且 coercion graph 没有边指向 `D`：`?x := D(新 parameter)`，参数的 sort 取 `D` 的 arity 对 `?x` 的 sort 的要求；然后 F2。对偶地，`C(As) <: ?x` 且没有边从 `C` 出去。
- **F6** parameter 之间的 subtype constraint 成环：环上各成员相等，unify；两个不同的 head 相遇时 E0。
  - 第一个 choice step 之前跑一次 Tarjan 算法。
  - 之后，环只在一条两个 parameter 之间的 constraint 进入拓扑序时闭合。constraint 有两种方式进入它：
    - 一个 forced step 新加一条；
    - 一个 parameter 被赋成另一个 parameter（合并，不论是哪一步做的，F6 自己的 unification 也算）：它剩余的每条到第三个 parameter 的 constraint，以代入之后的形式重新进入。
  - 每次进入都对照维护着的 parameter 拓扑序来检查，用 Haeupler、Kavitha、Mathew、Sen、Tarjan 的双向搜索；检查是 forced step 的一部分（在造成这次进入的那一步里，或 worklist 取到这条 constraint 时），在到达不动点之前做完，在状态的每个副本里都做。
    - 还没有位置的 parameter 排在所有已有位置的之下或之上，取与这条 constraint 一致的那一端。
    - 与拓扑序一致的进入花 O(1)；一个 part 里 m 次进入总共 O(m^{3/2})。
    - 用的是论文第 3 节的搜索（Figure 6、7）：从新 constraint 的上端向前、从下端向后；每一步在「还有 constraint 没走过的、最低的向前 parameter」上向前走一条，在「还有没走过的、最高的向后 parameter」上向后走一条，只要前者在拓扑序里低于后者。
      - 搜索只沿已经进入拓扑序的 constraint 走：还在 worklist 上等着的 constraint（新加的，或一端刚被合并的）不算，它们各自进入时再查。
      - 论文的 Figure 7 照字面漏掉一种环：同一步里向前和向后走到同一个还没访问过的 parameter 时，它把这个 parameter 同时放进两个集合然后继续，可能就此结束而不报环。实现在这里报环（原型的变异检查证实去掉这一条会漏环）。
      - 没有环时按论文第 3 节重排：只移动搜索访问过的 parameter 的一部分，各组内部保持原来的先后。
      - 发现环时，把找到的那条环上的各 parameter unify；同一个强连通分量里别的 parameter，由合并造成的重新进入逐个查出。
    - 拓扑序本身是一张可以在任意位置插入的有序表（Dietz 与 Sleator 的标号法）：比较两个 parameter 的先后是比较两个整数标号；标号用完时把相邻的一段重新分配。
  - 一个在拓扑序里有位置的 parameter 被赋成一个没有位置的 parameter 时（合并，或带 sort 的 unification 新建的那个），后者取前者的位置。
    - 有好几个 parameter 同时被赋成它时，取其中出现在更多剩余 constraint 里的那个的位置。
    - 所以一条已经进入拓扑序的 constraint，两端按当前的 substitution 读出来若仍是 parameter，就都有位置。
  - 发现环时，环上其余的 parameter 都直接赋成其中出现在最多剩余 constraint 里的那个（7.6「合并的方向」），不一个接一个地连成链。
  - F6 在 fit trial 里也运行，因为试探的结论按全部 forced step 定义。
- **F7** operator obligation 的 `type(t)` 不再是 parameter 时：
  - head 是 `fun`：与 `?d ⇒ ?r` unify；
  - head `C ≠ fun` 且有边 `C → fun`：subtype `type(t) <: ?d ⇒ ?r`，insertion point 是「这个 operator」（然后 F3）；
  - 固定类型变量：E0；
  - 别的 head：E1（「operator not of function type」）。

### 7.6 choice step

**图 G**。没有 forced step 适用时，G 的点是：未赋值的 parameter；以及每个剩余的 subtype constraint 的每个带 head 的一侧各一个点（按出现计，两个 constraint 里相同的类型是两个点）。每个剩余的 `T <: U` 是一条边 `T → U`。
在 forced step 的不动点，每个剩余的 constraint 至少一侧是 parameter，所以带 head 的点恰有一条边，G 的每条路径都穿过 parameter。

- 一个 parameter 的 **typed lower bound**：G 里能到达它的带 head 的点。**typed upper bound** 对偶。
  - 一个等待中的 operator obligation 给它的 `type(t)` 多算一个 typed upper bound `fun`。
- `?y` 在 `?x` 的 **below**：G 里从 `?y` 能到 `?x`。**above** 对偶。
- 一个 parameter 的 **head set**：位于它每一个 typed upper bound 的 head 之下（含相等）的那些 head；没有 typed upper bound 时是全部 head。
  - 对 obligation 给的上界 `fun`：`fun` 以及有边指向 `fun` 的 head。
- 被选中的 parameter `?x` 的 **region**：对 C1 是经由未赋值 parameter 能到达的、`?x` below 的未赋值 parameter；对 C2、C3 是 above 的。

**waiting part**。一个 part 等待，是指它含有某个等待中的 operator obligation 的 `?d` 或 `?r`，或含有一个只出现在某个未决 deferred node 的类型的结果部分的 parameter。choice step 不选 waiting part 里的 parameter。

**各步**对整个状态一起做，按下面的次序：每一轮取 C1、C2、C3 里第一个在任何地方能选出 parameter 的那一步，并把它选中的全部赋值。
不同的 part 不共用未赋值的 parameter，所以每个 parameter 得到的值与单独处理它所在的 part 时相同；可能不同的只是几个错误里报哪一个。
- **C1，从下往上取最小类型**。选出不在 waiting part 里、有 typed lower bound、并且 below 没有任何有 typed lower bound 的 parameter 的那些 parameter。各取最小值。一轮里选中的全部同时赋值；然后 forced step；然后再 C1。
- **C2，用户的变量，从上往下取最大类型**。选出不在 waiting part 里、有 typed upper bound、并且 below 没有未赋值的「变量的 parameter」的那些「变量的 parameter」。各取最大值。同时赋值；forced step；回到 C1。
- **C3，其余的，从上往下取最大类型**。选出不在 waiting part 里、有 typed upper bound、并且 below 没有未赋值 parameter 的那些 parameter（数字、`[]`、`id` 这类常量的实例）。取最大值；同时赋值；forced step；回到 C1。
- **再没有别的可走时**（C1 到 C3 在各处都选不出），按这个次序：
  1. 还有未决的 node：一个 final round（11.5）；然后回到 forced step。
  2. 还有等待的 operator obligation：全部同时取 `type(t) = ?d ⇒ ?r`；forced step；回到 C1。实际上只有自指的 operator 会走到这里。
  3. **C4**：剩下的 parameter 都没有 typed bound；把 G 的每个 weakly connected part 各自 unify（原版的 `unify_params`）。

**取值**。对选中的、sort 为 `S` 的 parameter `?x`，**候选 head** `h` 满足：
1. C1：`h` 在每个 typed lower bound 的 head 之上（含相等）。C2、C3：`h` 在 `?x` 的 head set 里。
2. `h` 容许 `S`（不带类型参数的 head 用 `Sign.of_sort`，否则用 `Proof_Context.arity_sorts`）。
3. 给 `?x` 的 region 里每个 parameter `?p`（sort 为 `S'`）都留下一个符合它 sort 的类型：
   - C1：region 里每个 `?p`（包括空 sort 的）：`?p` 的 head set 里有某个在 `h` 之下（含相等）的 head 容许 `S'`。
   - C2、C3：region 里每个非空 sort 的 `?p`：`?p` 的 head set 里有某个在 `h` 之上（含相等）的 head 容许 `S'`。
   - 这是原版的 `ex_styp_of_sort`，把每一步的方向说明了。
   - 它每轮算一次：把这一轮选中的各 parameter 的 region 并起来走一遍，按维护着的拓扑序，从离选中的 parameter 最远的一端开始（C2、C3 从上方，C1 从下方）。用带备忘的深度优先遍历也可以，算出的集合相同。
   - 这一遍给每个 parameter 算出「region 里在它那一侧之外的 parameter」的 (sort, head set) 对的集合（不重复）：它在那一侧的各个未赋值邻居自己的对，加上邻居的集合。C2、C3 略去空 sort 的对。
   - 候选 `h` 通过，是指 `?x` 的集合里每个对 (S′, HS) 都满足：HS 里有一个在 `h` 之上（C2、C3；对 C1 是之下）、容许 S′ 的 head。这个测试按 context 缓存。
4. **fit**：赋值 `h(新 parameter，参数的 sort 取 h 的 arity 对 S 的要求)` 并运行它触发的 forced step，不冲突。

**一轮的做法**：
- 条件 2、3 对一个 head 只在用到时才测，至多测一次：按 coercion graph 的升序（C1）或降序（C2、C3）走条件 1 留下的 head，已经找到一个通过的 head 之后，在它之上（C1）或之下（C2、C3）的 head 不再测。
  - 这样得到的极小（极大）候选，与把每个 head 都测一遍再挑出来的相同；常见的情形（最小的那个 head 就通过）只测一个 head。
  - 下一条里单个的 fit trial 用同一个次序、同一条「越过已找到的」规则，只是「通过」再加上 fit。
- 如果每个选中的 parameter 在条件 1 到 3 下都恰有一个极小（C1）或极大（C2、C3）的候选：把它们全部一起赋上，在状态的一个副本上运行一次 forced step；不冲突，这些就是取值，副本成为新状态。
- 否则（某个选中的 parameter 有好几个极小或极大的候选，或者合并赋值冲突了），在这一轮之前的状态上对每个选中的 parameter 做单个的 fit trial，按 coercion graph 的升序（C1）或降序（C2、C3），直到知道它的极小（极大）fitting 候选。
  - 一个都没有：E2（C1）或 E3（C2、C3）。有好几个：E4（歧义，列出它们）。
  - 有好几个选中的 parameter 在单个的 fit trial 之后没有取值时：这一轮报其中类别最小的那个错误（E2、E3 先于 E4；类别按第 12 节「改报成 E4」之后的算），同一类别里报最先创建的那个 parameter 的。
    - 所以单个的 fit trial 对每个选中的 parameter 都做完，报哪一类错误不依赖试的先后。
  - 然后把这一轮的取值全部一起赋上；此时再冲突是 E4（这一轮的选择互相冲突，列出取值相冲突的 parameter）。

**为什么是这个次序**：
- C1 先于 C2：一个有带类型操作数的常量实例（`=`、`≤`、`+`、`insert`）先取能容下这些操作数的最小类型，然后它 below 的变量才定类型；变量随后取它所有上界（包括这些实例）之下的最大类型。
  - 所以与一个有类型的 term 比较的变量，最多取到那个 term 的类型，不论比较写成 `=`、`≤`、`x ∈ {n}` 还是 `x ∈ A`；coercion 落在变量自己的用处（`sqrt (real x)`），打印出来看得见。
- 极小的 parameter 先做、并且一轮同时做：一个 parameter 的取值只依赖它 below 的取值，所以选中的那些之间没有先后问题。逐个赋值需要一个次序：按文本的次序，读法就依赖合取项的顺序；按别的次序，就是打破平局。
  - 例：逐个赋值时，`x = q ∧ x = r`（例 9）读成 `x :: rat`，`x = r ∧ x = q` 读成 `x :: real`；`M = A1 ∧ M = A2`（第 9 节）同样把 `M` 定成先出现的那个 `Ai` 的类型。
- C2 先于 C3：没有下界的常量实例不能在它所服务的变量定下来之前把类型往上推。这是性质 P6 成立的原因。

**这些轮怎样计算**（上面的轮是规格；这里是实现，结果必须与规格相同，由测试 T14 (b)、(c) 检查）：
- **状态是持久的**：substitution、带来源的 constraint、obligation、记录、维护的数据、拓扑序都是函数式的表（`Vartab`、`Inttab`）。fit trial 或 final round 的副本就是一个状态值，丢掉或留下，不需要撤销。
- **维护的数据只经由对状态的改动而变**。一次改动是下列之一：
  - 加入一条 subtype constraint；
  - 去掉一条 subtype constraint；
  - 给一个 parameter 赋值：赋成任何类型，不论是哪一步做的（forced step、choice step、为 examination 的答案生成的约束、等待的 operator 取函数类型、C4，以及带 sort 的 unification，它会把 parameter 赋成一个新建的 parameter）；
  - 加入、解决或决定一个 operator obligation 或 deferred node。
  - 合并就是把一个 parameter 赋成另一个 parameter。
- **维护的数据**是：标志、计数器、head set、ready set、waiting part 的标记。
- **试探只记日志**：fit trial、步骤 2b 的试探、以及一轮的合并赋值在确认 fit 之前，都不更新维护的数据。
  - 每次改动往状态里的一份日志追加一项，花常数时间（一次赋值是一项，不管有多少 constraint 含这个 parameter）。
    - 「去掉一条 constraint」的那一项带着这条 constraint 本身：重新扫 waiting part 时要用它里面的 parameter。
  - 丢掉副本就丢掉了它的日志。
- **日志在求解器接着用的状态的每个不动点应用并清空**，在 11.4 的 examination 之前、下一次选择之前：
  - 一轮提交之后；应用了一个 examination 的答案之后；一个 final round 之后；等待的 operator 取函数类型之后；以及 11.5 求解一个 final round 的副本时，在那个副本里。
  - 第一个不动点应用的是生成阶段的日志，其中每条 constraint、每个 obligation、每个 node 都是加入的；维护的数据没有别的初始化。
    - 「哪些 parameter 是变量的 parameter」不在其内：它的初值在生成之后从各变量的类型与 type slot 算一次（第 0 节的定义），此后按「应用一份日志」的最后一条更新。
- **应用一份日志**。它碰到的是这些 constraint 和等待中的 obligation：
  - 它加入、去掉、解决或决定的；
  - 上一次应用时持有的、其中出现了「日志赋了值的 parameter」的（经由上一次应用的状态找到，那个状态是持久的）。
  - 每个被碰到的 constraint 或 obligation，以上一次应用时持有的形式离开维护的数据；如果它还在，再以当前的形式（按当前的 substitution 读）进入。
  - 被赋值的 parameter 离开每个 ready set；它若是变量的 parameter，它的值里的 parameter 都成为变量的 parameter。
- **拓扑序不是维护的数据**：它属于 forced step，forced step 在每次改动时更新它，在 fit trial 里也一样（F6，7.5）；丢掉副本就丢掉了这个改动。
- 对每个未赋值的 parameter `?x`，求解器维护：
  - 两个标志「有 typed lower bound」「有 typed upper bound」。各自只置一次。
  - 给 C1 用的计数器：剩余的 constraint `?p <: ?x` 里，`?p` 未赋值且有 typed lower bound 的条数。
  - 给 C2 用的计数器：剩余的 constraint `?p <: ?x` 里，`?p` 未赋值且有「C2 的性质」的条数。
    - 一个 parameter 有 C2 的性质，恰当它是变量的 parameter，或它的 C2 计数器为正。
    - 一个变量的 parameter 被赋值时（不论是哪一步赋的），它的值里的每个 parameter 都成为变量的 parameter；一个 parameter 在自己被赋值之前一直是。
    - `?p` 得到或失去这个性质时，`?x` 的 C2 计数器加一或减一，`?x` 可能随之得到或失去这个性质。
  - 给 C3 用的计数器：剩余的 constraint `?p <: ?x` 里，`?p` 未赋值的条数。
  - 它的 head set，向下维护，只会缩小，最多缩 H 次：这个 parameter 在历次应用日志时有过的每个 typed upper bound（直接的，或经由它上方的 parameter 的）之下（含相等）的 head。
    - 它包含于定义里的 head set（上面「head set」），在每个还存在读法的不动点上与之相等。
    - 它更小，只在这之后：它上方的某个 parameter 被赋了一个 head，这个 head 不在经由那个 parameter 到达的某个 typed upper bound 之下。从那个 head 到那个上界的 constraint 还留着，所以此后不存在读法。
    - 例：`on_other (id (if b then w else c))`，用例 7 的类型，另有 coercion `big ⇒ topx`。C1 给 `if` 的实例取 `big` 之后，按定义 `w` 的 parameter 的 head set 是 {`big`, `small`, `mid`}，维护的是 {`mid`}；第 2 轮在两个版本里都以 E2 告终。
    - 在 view 构成的森林里它是某一个 head 之下的集合，就存成那个 head。
- 计数器数的是 constraint 的条数，不是 parameter 的个数，所以合并时不需要去重。
- **一条持有的 constraint `T <: U` 贡献什么**（按当前的标志与性质）：
  - `U` 是未赋值的 parameter 时：`T` 是未赋值的 parameter，就给 `U` 的 C3 计数器加一；`T` 还有 lower 标志，再给 C1 计数器加一；`T` 还有 C2 的性质，再给 C2 计数器加一。`T` 带 head 或有 lower 标志，就置 `U` 的 lower 标志。
  - `T` 是未赋值的 parameter 时：`U` 带 head 或有 upper 标志，就置 `T` 的 upper 标志；并把 `T` 的 head set 限制到 `U` 的 head 之下（含相等）的 head（`U` 带 head 时），或限制到 `U` 的 head set（`U` 是 parameter 时）。
  - 一个等待中的 obligation 给它的 `type(t)` 贡献 typed upper bound `fun`（上面「head set」）。
- 一个标志、C2 的性质或一个 head set 变了，这个 parameter 所持有的 constraint 的贡献就跟着变，所以要**传播**：lower 标志与 C2 的性质向上，upper 标志与 head set 向下。
  - 标志只会被置，head set 只会缩小，所以一条 constraint 离开时从不清除标志、也不放大 head set；计数器和 C2 的性质两个方向都会变。
- **合并不需要自己的规则**：应用日志时碰到被赋值的 parameter 的那些 constraint，它们以落在「它被并入的那个 parameter」上的形式进入维护的数据。
  - 由此得到：标志的「或」、计数器之和、被赋值的 parameter 上方各 parameter 的正确计数，以及由 F1 去掉的 `T <: T`。
  - head set 是按重新进入的 constraint 的界求交得到的；在还存在读法的运行里它等于两个 head set 的交。
- **合并的方向**：求解器（7.5、7.6）unify 两个未赋值的 parameter 时，被赋值的是出现在较少的剩余 constraint 与等待中的 obligation 里的那一个。
  - 「出现」按第 0 节的意思，算类型内部的出现，按这次 unify 之前的状态数；两者一样多时赋第一个，同原版。
  - 这不改变任何读法：most general unifier 在重命名意义下唯一（7.3），也没有哪一步依赖 parameter 的名字（P9）。报错文本里各项的次序不能取自 parameter 的编号（第 12 节）。
- **ready set**：C1、C2、C3 各有一个，装着此刻满足该步选择条件的未赋值 parameter：它的标志成立；它的计数器为 0；对 C2 还要它是变量的 parameter；它不在 waiting part 里。
  - 一个 parameter 的这些输入之一变了（计数器、标志、是否变量的 parameter、是否等待、被赋值或被合并），就只重新判断这一个 parameter，把它加入或移出。
  - 一轮取的是第一个非空的 ready set 的全部。
- **等待是精确计算的**。在第一个不动点，从 waiting root 出发沿剩余的 subtype constraint 扫一遍，标出 waiting part 里的 parameter。
  - **waiting root** 是：每个等待中的 obligation 的 `?d`、`?r` 里的 parameter；只出现在某个未决 node 的类型的 result part 里的 parameter。
  - 此后每次应用日志时，重新扫这样的每个 part：它含有一个被日志碰到的 parameter，而这个 parameter 在上一次应用时带着标记，或现在是 waiting root。
  - 被日志碰到的 parameter，指代入当前的 substitution 之后出现在下列各处的：
    - 日志加入或去掉的 constraint，或含有日志赋了值的 parameter 的 constraint；
    - 日志加入或解决的 obligation 的 `?d` 与 `?r`；
    - 日志加入、决定或 refine 的 node 的类型；
    - 日志赋了值的 parameter 的值。
  - 扫一个 part：先去掉它的标记，再从它里面的 waiting root 标起。别的 part 保持原样。
  - 只有下列事件会碰到带标记的 parameter 或造出新的 waiting root，所以只有在它们之后才有 part 被重新扫：F7 解决了一个等待中的 obligation；应用了一个 examination 的答案（`Decide`、`Refine`）；一个 final round；等待的 operator 全部取函数类型（「再没有别的可走时」的第 2 条）。
  - C4 不改变等待：走到它时已经没有 waiting root。
  - 第一个不动点上没有 waiting root 时，那一遍什么都不标。
- 一个 parameter 在 C1 里被选中时，它 below 所有有 typed lower bound 的 parameter 都已赋值，所以它的 typed lower bound 恰好是它直接的带 head 的前驱，条件 1 的取值不需要走图。
- **要检查的 node 靠一张索引找到**，不在每个不动点把全部 node 过一遍（检查的条件在 11.4）：
  - 维护的数据里有一张索引：一个未赋值的 parameter 出现在哪些未决 node 的类型里。
    - 它在应用日志时更新：被赋值的 parameter 的条目移到它的值里的 parameter 上；新的 node 进入；已决定的 node 离开。试探不维护它。
  - 一次应用日志碰到的 node 是下面四种的并：
    - 新加入的 node；
    - 类型里含有日志赋了值的 parameter 的 node（经由上一次应用时的索引找到）；
    - 被一次决定标记的 node（11.4）；
    - 类型里含有「被日志碰到的 parameter」的 node（上面「等待」里的定义）。
  - 一个不动点只在这些 node 里按 11.4 的条件挑出要检查的。「不出现在任何剩余的 subtype constraint 里、也不在 waiting part 里」从「哪个 parameter 出现在哪些 constraint 里」的索引和 waiting part 的标记读出。
    - 为什么这四种就够：一个 parameter 离开它最后一条 constraint，只在那条 constraint 被去掉时，那时它被日志碰到；它不在任何 constraint 里而离开 waiting part，只在它原是 waiting root 而不再是时，那时它也被碰到。
  - `Refine` 没有自己的日志项：它经由自己那次 unification 的赋值进入维护的数据。
  - final round 的副本去掉未决的 node 时，每个记成「一个 node 离开」（与决定用同一种日志项），好让它们的 waiting root 的标记在副本里被扫掉。
  - 应用了 examination 的答案之后、一个 final round 之后，日志在循环的下一个不动点应用（这些答案引起的 forced step 走完之后），不在答案之后立刻另应用一次。

### 7.7 插入

带着最终的 substitution 走一遍决定之后的 batch（即 E(C)）。两侧最终类型不同的 marker 换成按它的来源记录构造出的 coercion；其余的 marker 去掉。
- F3 记下 `(c, θ)` 的地方：「后面的 coercion」作用于按 θ 实例化的 `c`，再作用于「前面的 coercion」。
- 两个类型 head 相同、内部不同的地方：`C` 的 map function 作用于各参数的 coercion，相等处用恒等。
- 别处不插。

形式：
- coercion 的 term `co` 是闭的；构造成 β-normal、η-short（`map g2m Gs`，不是 `map (λuu. g2m uu) Gs`）；用 `Term.betapply (co, u)` 应用。
- `u` 是 abstraction、而 `fun` 的 map function 把它作用到一个参数上时，那一个 redex 被收缩，abstraction 保留 `u` 的 bound 名（`λH. units (g2m H)`）；这个 abstraction 的 type slot 是该 coercion 的源类型。
- 引擎不化简用户自己写的 redex；default 模式随后在 stage 0 把整个 term β-规范化（同今天），pattern 模式保留它们。
- body 处的值域 coercion（binder 规则）给出 `Abs (x, S, co b)`；operator 的 coercion 给出 `co t`。
- 最后 `Type_Infer.finish`。

### 7.8 batch

- 整个 batch 是一个约束问题。不同 term 之间共用的变量共用它的 parameter；除此之外没有东西连接两个 term。
- 一轮可以选中好几个 part 里的 parameter，但每个取值只依赖被选中的 parameter 自己所在的 part（不同的 part 不共用未赋值的 parameter），所以一个 part 的解不依赖另一个。part 只经由 parameter 连接（`real` 这样不含 parameter 的类型不连接任何东西），所以同一个 batch 里两个不相干的数值命题是两个 part。
- 引擎内部没有从一个算法回退到另一个算法的事，所以一个失败的 term 不改变另一个 term 的读法。

### 7.9 例子

**例 1，带类型的数值 binder**。`∀n::nat. sqrt n ≤ n - 1`，在 `Complex_Main` 上。
- 普通类型推断失败（`sqrt` 要 `real`）。binder 规则使 type slot 是 `nat`。
- `n - 1`：`-` 的实例 `?m` 有下界 `nat` 和数字的 `?one`；`≤` 的实例 `?l` 有下界 `real`（来自 `sqrt n`）和 `?m`。
- C1：`?m := nat`。F5：`?one := nat`。再 C1：`?l := real`。
- 读成 `∀n. sqrt (real n) ≤ real (n - 1)`。原版读成 `∀x. sqrt (real x) ≤ real x - 1`（实测）。

**例 2，只用在多态位置上的变量**。`∀H. units (id H) = {} ⟶ H = K`，`K :: 'a grp`。本例另外声明 `'a ogrp` 和 coercion `o2g :: 'a ogrp ⇒ 'a grp`，使得有边指向 `grp`。
- 约束：`All` 的 `?a <: ?h`（type slot）；`?h <: ?i`（`id`），`?i <: 'b mon`；`?h <: ?e` 和 `'a grp <: ?e`（`=`）。
- C1：`?e := 'a grp`。C2：变量的 parameter `?h` 的 typed upper bound 是 `mon`（经 `?i`）和 `grp`，两者之下最大的 head 是 `grp`。C1：`?i := grp`。C3：`?a := grp`。
- 没有 `o2g` 时（第 0 节的 stand-in，即第 9 节实测的情形）没有边指向 `grp`：C1 的第一轮之后 F5 就给出 `?h := 'a grp` 和 `?a := 'a grp`，读法相同。
- 读成 `∀H. units (g2m (id H)) = {} ⟶ H = K`，`H` 是 group，两种顺序都是。原版在这个顺序下 `H` 是 monoid，对调后是 group（实测）。

**例 3，为什么变量先于常量实例**。`0 < sqrt (n - 1) ∧ P_int n`，`n` 没写类型，`P_int :: int ⇒ bool`。
- 约束：`?n <: ?m`，`?one <: ?m`，`?m <: real`；`?n <: int`；`<` 的 `?zero <: ?lt`、`real <: ?lt`。
- C1 只选 `?lt`：`?lt := real`。C2 选 `?n`，上界是 `int` 和（经 `?m`）`real`：`?n := int`。C1：`?m := int`。C3：`?one := int`、`?zero := real`。
- 读成 `0 < sqrt (real (n - 1)) ∧ P_int n`，与 `fixes n :: int` 后相同（原版声明后的读法实测也是它）。
- 假如 `?one` 与 `?n` 一起赋值，它会经 `?m` 得到 `real`，减法就落在 `real` 上，P6 不成立。

**例 4，公共的上层类型**。`(n::nat) = (i::int)`：`=` 的实例 `?e` 有两个直接的带类型下界 `nat` 与 `int`；两者都有 coercion 出去，F5 不适用。C1 取两者之上最小的 head `int`；forced step 插入 `int`：`int n = i`（实测：一轮，一次 fit trial；两种顺序相同）。
- `G = M`（`G :: 'a grp`，`M :: 'a mon`）读成 `g2m G = M`，但不经过 C1：没有 coercion 从 `mon` 出去，F5 在第一个不动点就给 `?e` 取 head `mon`，一轮 choice step 也不做（实测）。原版报错（实测）。

**例 5，写在没声明变量上的类型**。`(x::real) = 2 ∧ x ≤ card A`，`x`、`A` 没声明。
- 步骤 2b：`x` 有一个所写的类型 `real`，`?x = real`。
- C1：`=` 的实例取 `real`，`≤` 的实例取 `real`（`real` 与 `nat` 之上最小）。
- 读成 `x = 2 ∧ x ≤ real (card A)`，`x :: real`，两种顺序都是。原版对调后 `x :: nat`（实测）。

**例 6，类型来自上下文的 operator**。`∀M∈Ms. M A = 0 ⟶ M = N`，`Ms :: 'a measure set`，`N :: 'a measure`，`emeasure` 登记为到 `fun` 的 coercion。
- `M` 的 type slot `?p` 有下界 `'a measure`。`M A` 是 `?p` 上的 obligation，它等待，并给 `?p` 算一个上界 `fun`。
- C1 选 `?p`：`measure` 之上、`fun` 之下最小的 head 是 `measure`。F7 经 `emeasure` 解决 obligation。
- 读成 `∀M∈Ms. emeasure M A = 0 ⟶ M = N`。原版（用 stand-in 实测）读成 `emeasure x = emeasure N`，命题更弱。

**例 7，条件 3**。类型 `small`、`big`、`mid`、`other`；coercion `s2b :: small ⇒ big`、`m2b :: mid ⇒ big`、`m2o :: mid ⇒ other`；`c :: small`，`on_other :: other ⇒ bool`；文本 `y = c ∧ on_other y`，`y` 没声明。
- 约束：`?y <: ?e`，`small <: ?e`；`?y <: other`。
- C1 选 `?e`。候选 `small`：`?y` 在它的 region 里，head set 是 {`other`, `mid`}，其中没有在 `small` 之下的，条件 3 排除 `small`。候选 `big` 通过：`?e := big`。
- C2：`?y` 取 `big` 与 `other` 之下最大的 `mid`。读成 `m2b y = s2b c ∧ on_other (m2o y)`。原版报错（实测）。

**例 8，左结合的长和（开销）**。`a1 + a2 + … + aN ≤ r`，`ai :: nat`，`r :: real`。
- C1 的第 k 轮只选第 k 个 `+` 的实例，共 N 轮。有维护的计数器时，每轮除它的 forced step 外花 O(1)，每个 region 为空，所以求解是 O(N)。
- 读成 `real (a1 + … + aN) ≤ r`。

**例 9，同一轮里互相冲突的最小值**。`x = q ∧ x = r`，`q :: rat`，`r :: real`，`x` 没声明。
- C1 第一轮同时选中两个 `=` 的实例，最小候选分别是 `rat` 和 `real`。合起来：`?x <: rat`，F5 使 `?x := rat`，然后 `rat <: real` 没有 coercion，冲突。各自单独都 fit：E4，两种顺序都是。原版也报错（实测）。
- 读法是存在的（`x` 取 `rat`、`real`、`int`、`nat`、`complex` 都行）。按第 1 节第 5 条，这里报错并要求写类型是可接受的；`(x::real) = q ∧ x = r` 读得出。
- 这种地方，文本读不读得出、读成什么，可以依赖比较对象嵌套得多深，但不依赖书写先后（两行都由原型实测）：
  - `x = q ∧ x = r + 0` 读成 `x :: rat`。第一轮给第一个 `=` 的实例 `rat`，同时给 `+` 的实例 `real`；没有边指向 `rat`，F5 于是定下 `x := rat`；第二轮给第二个 `=` 的实例 `complex`。
  - `x = q + 0 ∧ x = r` 读成 `x :: real`。第一轮给 `+` 的实例 `rat`，给第二个 `=` 的实例 `real`；第二轮里条件 3 为第一个 `=` 排除 `rat`（`x` 的 head set 这时是 {`real`, `int`, `nat`}），它于是得到 `complex`；C2 给 `x := real`。

**例 10，每个变量都声明了也需要 fit trial**。类型 `l1`、`l2`、`m1`、`m2`、`kk`；每个 `l` 到每个 `m` 都有 coercion，另有 `kkm2 :: kk ⇒ m2`；`p :: l1`，`q :: l2`，`r :: kk`；文本 `(if b then p else q) = r`。
- C1 选 `if` 的实例；`m1` 与 `m2` 都是 `l1`、`l2` 之上的极小者。试 `m1`：`kk <: m1` 没有 coercion，不 fit。`m2` fit。
- 读成 `(if b then l1m2 p else l2m2 q) = kkm2 r`。原版报错（实测）。

## 8. 性质

范围：这些性质说的是 stage −100 的检查收到的 batch。更早 stage 的检查可能已经改写过它：concept 在 stage −200 的那一步对 concept 类型就是这样。

- **P1 结果类型正确**。每个插入的 coercion 由它的 insertion point 解出的类型构造，别处都是成立的等式；stage 0 还会再检查一遍。有论证。
- **P2 普通类型推断读得出的 batch，读法与今天完全相同**。读源码可证；原版一侧在 23 段文本上实测。
  - 有活动的 node kind 时：能处理 node 的推断在 stage 0（关着 coercion）读得出的 batch（含 final round），在 −100（开着 coercion）读成相同的 term，按构造成立。
    - 条件：−100 与 0 之间没有别的 term check（在 `Complex_Main` 上实测没有）；没有 kind 的答案依赖 `coercion_enabled`。
  - 对 concept 的推论：它在 stage −200 的那一步单独就能使之可类型化的文本，读法不变。
- **P3 写出来的类型成立**。变量的类型是它声明的类型，或 binder 上写的类型，或（两者都没有时）它各次出现上所写类型里最小的那个（其余的是转换）。`(t :: T)` 的类型是 `T`。有论证。
  - P3 说的是推断给出的类型。`fun` 的 map function 转换一个 abstraction 时，插入会收缩那个 redex（7.7），bound 变量于是绑定在 coercion 的源类型上，也就是上下文的类型；它的 binder 或某次出现上写了类型时也一样。
  - 例（原型实测）：`map (λH :: 'a mon. units H = {}) Gs`（`Gs :: 'a grp list`，CM）读成 `map (λH. units (g2m H) = {}) Gs`，`H :: 'a grp`。命题是所写的那个 abstraction 与 coercion 的复合，含义不变；打印出的 binder 类型不是所写的。
  - 类型写在某次出现上时也一样（原型实测）：`∀H∈S. units (H :: 'a mon) = {}`（`S :: 'a grp set`，CM）读成 `∀H∈S. units (g2m H) = {}`，`H :: 'a grp`。
- **P4 读法不依赖书写先后**（合取项、`=` 的两侧、`if` 的分支、batch 里的 term）。有论证；测试 T3 检查。
  - list 的元素的次序不在其内：list 是嵌套的项，元素换位置就是换了嵌套的层（第 2 节第 14 条）。
  - 别的右结合的构造子链不在其内：set 字面量对称，只是因为 `set` 在 HOL 里没有 map function（第 14 节）；在声明了这样一个 map function 的 theory 里，coercion 落在哪里、没写类型的元素取什么类型，可以随嵌套而变，同任何子项一样。
  - **例外**：有 node kind 答 `Choose` 的 batch，按那个 kind 自己的规则读。引擎自己的各步（包括一个 final round 里应用哪些答案）不依赖书写先后。
    - concept 的 kind 现在不答 `Choose`：类型挑不出候选时它报错（第 3 节第 5 条）。
  - 不管的：`Type_Infer.finish` 给剩余类型变量起的名字；几个错误里报哪一个。
- **P5 batch 里一个 term 只经由共用的 free 变量、schematic 变量或 parameter 影响另一个**。有论证。
- **P6 把引擎选出的类型声明出来，读法不变**。有论证；条件：取上确界、下确界的地方它们唯一。原版没有这条性质（实测）。
- **P7 有读法就找得到**。
  - 「读法」指：insertion point 处的 coercion，由登记的 coercion 和 map function 构成，每个 parameter 一个类型，每个变量的类型如 P3 所说。
  - **不带类型参数的 head**：有论证，条件是（对出现的每个 sort）coercion graph 的每个 weakly connected part 是一个 lattice。这也是原始论文证明完备性的条件。
    - `Complex_Main` 只因为 `rat` 而不满足（`rat` 与 `nat`、`int`、`real` 没有公共下界）。view 构成的森林里只要某个 head 有两个孩子就不满足。
    - `HOL-Library.Extended_Real` 也不满足：`complex` 与 `ereal` 都在 `real` 之上，却没有公共的上层类型。所以 `f x ∧ g y ∧ x = y`（`f :: complex ⇒ bool`，`g :: ereal ⇒ bool`）是 E4，虽然 `x, y :: real` 是一种读法。
    - 不满足的地方，同一轮的取值可能冲突：有读法却报 E4。这样的文本都涉及一个没写类型的变量，给它写上类型冲突就消失。
    - 条件 3 和 fit trial 能在这些条件之外找到读法（例 7、例 10）。
  - **带类型参数的 head**：是猜想。已知的缺口，结果都是报错，从不是另一种读法：
    - 现在判定 fit 的，之后可能因为某个 invariant 参数被后面的步骤定下而不 fit；不回溯。
    - fit trial 相互影响的同时选择：任何顺序下都是 E4。
    - 兄弟 view 共用一个没写类型的变量（`H = G ∧ H = R`）：E4。
  - **operator**：类型未定的 operator 等待；只有自指的 operator 才取默认「它是函数」。
  - 不满足条件的地方引擎报错；它从不搜索。
- **P8 终止**。由 7.4 的个数防护保证：不创建 parameter 的一段过程不可能无限进行。
  - F1 和 F2 使 constraint 变小；F4、F6 和 unification 给 parameter 赋值或把它们合并；带 sort 的 unification 只在严格扩大一个 sort 时才创建 parameter；每个 obligation 只解决一次；每个 choice step 都给一个 parameter 赋值；每个 final round 要么决定一个 node，要么以报错告终。
  - 有读法的文本远在防护之下，这一点是论证，不是证明。
- **P9 引擎不做任意的选择**。有几种读法时取 7.6 的规则给出的那一种，不给消息（`coercion_trace` 会显示）。规则没有唯一答案时报错并列出候选。引擎没有任何一步依赖书写先后、parameter 的编号或打破平局的办法。node kind 可以按自己的规则在候选之间选（`Choose`），只在没有任何 kind 能决定任何东西的 final round 里。
- **P10 stage 循环会停**。输出不需要 coercion 就能类型化，也不含未决的 node。
- **P11 开销**。
  - 普通类型推断读得出的 batch：prepare 加一遍 walk；第二次调用立刻返回。
  - 需要 coercion 的 batch：prepare 一次；尝试走到第一次冲突为止（不构造报错文本）；生成；forced step 与 choice step；插入与 finish；第二次调用立刻返回。（有 node 时另见 11.8。）
  - **求解器，每个 part，已提交的步骤**：O(H · (V + E + S)) 次 head 上的操作（表操作带一个对数因子）。V 是 parameter 的个数，E 是 subtype constraint 的个数，S 是求解器创建的类型的总大小。
    - 例外：从一个选中的 parameter 的候选里挑出最小（最大）的那些，最多 O(H²) 次 head 的比较（计在「看过的 head」里）。
      - 条件 2、3 只对「不在已找到的候选之上（之下）」的 head 测（7.6）；coercion graph 是一条链时每个选中的 parameter 只测一个 head。
    - F3 沿一条不是直接声明的 coercion 路径走时，要知道路径的第一步（第 6 节）。这一步对每一对 head 只算一次，记在 context 里（随 coercion 的声明失效）；求解时是一次查表。
      - 原型里它原先每次检查都重算；族 7b（100 个 head 的森林，N = 1）上这占了整个检查的六成多（分阶段计时，13.4）。
  - 维护数据的花费：每次改动在做它的那一步里花 O(1)；应用一份日志，每个被碰到的 constraint 或 obligation 花一步，另加传播。
    - 一个 parameter 只被赋成带 head 的类型一次，所以这些「碰到」总共 O(E + S)，另加合并造成的重新进入（见下）。
  - 可能超过这个上界的项，各有各的条件：
    - 合并赋值冲突的一轮最多花 1 +（选中的 parameter 数 × 候选数）次试探。它只发生在最小（最大）候选不 fit、或这一轮的选择互相冲突的地方；各次试探之间重复的工作超出常数倍，只会经由一个被许多 constraint 共用的 parameter，而只有没写类型的变量才有这样的 parameter。
      - 重复的是：这个 parameter 在每次试探里被赋值时，把它的每条 constraint 看一眼（7.5），并更新「哪个 parameter 出现在哪些 constraint 里」的索引；各花它的 constraint 条数那么多。
      - 例（13.4 的族 11，实测）：`M = A1 ∧ … ∧ M = AN`，`M` 没写类型，一轮冲突，N 次单个试探，每次都给 `M` 赋值：这两项是 Θ(N²)（N = 100 时约 4.4 万与 5.2 万，N = 1000 时约 404 万与 502 万），别的计数都是线性的。
    - 条件 3 每轮花「这一轮各 region 的并」乘以其中不同的 (sort, head set) 对的个数，后者不超过 batch 里的 sort 数乘以 H。一个 parameter 在好几轮里被走到，只会经由一个被许多 constraint 共用的 parameter。
    - 步骤 2b：一个变量上 d 个不同的所写类型要 d² 个试探 constraint（含 `_` 的所写类型每次出现各算一个）。
    - F6：与拓扑序一致的进入每条 O(1)；一个 part 里 m 次进入总共 O(m^{3/2})。m 把合并造成的进入也算在内。
      - O(m^{3/2}) 是论文对「只增加边」证明的、搜索走过的 constraint 条数的上界（它的 Theorem 3.3）。合并会把被赋值的 parameter 的 constraint 从拓扑序里拿出来再放进去，论文的证明不覆盖这种情形；这里把每次重新进入当作一次新增来计，是估计，不是证明。
      - 每一步挑「最低的向前」与「最高的向后」parameter 用有序的表，和别的表操作一样带一个对数因子；论文第 4 节的 soft threshold 能去掉这个因子，表本身是函数式的时候没有意义。
      - 有序表的标号重新分配：每次插入均摊 O(log n) 次（Dietz 与 Sleator）。新的最低或最高元素与相邻元素保持固定的间隔，所以只往两端加时不重新分配（族 12 实测：每层 5 次标号写入，与 N 无关）。
    - 合并：合并时被赋值的是出现在较少 constraint 里的那个 parameter（7.6），所以合并放回 7.5 的 worklist 的、重新进入拓扑序的、应用日志时碰到的 constraint，总共 O(E log E)；这里 E 把求解过程中存在过的每条 constraint 都算上。
      - 带 sort 的 unification 新建的 parameter 严格扩大一个 sort（P8），一个 parameter 的 sort 最多扩大「theory 里 class 的个数」那么多次，所以求 sort 的交最多再乘上这个因子。
      - 若按另一个方向合并，`rel G (id x1) ∧ … ∧ rel G (id xN) ∧ on_real n0`（13.4 的族 14）在第一个不动点就要 Θ(N²)。
    - substitution 里的链：parameter 一个接一个地被赋成另一个 parameter 时连成链，读一个 parameter 的值要走完整条链。
      - 求解阶段的合并按 7.6 的方向赋值（出现得少的那个被赋值），链因此通常很短；F6 把一个环上的 k 个 parameter 都直接赋成同一个（7.5），不连成长为 k − 1 的链。
      - 生成阶段的 unification（binder 规则）还不知道哪个 parameter 出现得多，按原版的方向赋值。
      - 普通类型推断读 N 个元素的 list 时有这样的长链，花 Θ(N²) 的时间（13.4 族 4 的 T*：N = 1000 时 1.3 秒）。引擎自己在族 4 上的时间，去掉 `Cons` 规则之后还没有重测。
    - 整个类型的读取：为了维护「哪个 parameter 出现在哪些 constraint 里」的索引（7.6），一个 forced step 要按当前的 substitution 把它那条 constraint 的两侧完整读一遍，应用日志时对碰到的每条 constraint 和 obligation 也一样（带 head 的类型的内部也读）。
      - 每次读取花的是这些类型的大小，不是一次 head 上的操作。
      - 在把两个深度为 d 的类型逐层拆开的 F2 上（`xs = ys`，`xs :: nat list … list`，`ys :: real list … list`），这是 Θ(d²)，步数是 Θ(d)。
      - T14 (a) 数它（「读过的类型节点」）；13.4 各族的类型深度有界，它随 constraint 的条数增长。
    - 等待：第一个不动点扫一遍；此后把 7.6 要重新扫的每个 part 扫一遍（都是等待的或刚开始等待的 part）。它超过上界，只在许多不在同一轮的事件碰到同一个大 part 的时候；这需要一串类型是 parameter 的 operator 共用一个没写类型的变量（有到 `fun` 的 coercion 时的 `h y y … y`：Θ(N²)）。
    - deferred node：一个不动点花在 node 上的，是这次应用日志碰到的 node 的个数（7.6 的索引）；另在结束时、每个 final round 之前、等待的 operator 取函数类型之前，各把 node 的表过一遍。
      - 每个 final round 解一个副本，花整个状态的大小。final round 的次数由 kind 的策略定：一次回答全部未决的 node 时是 1；每轮只回答一个时，k 个要 `Choose` 的组就是 k 个副本，Θ(k · 状态的大小)。
      - 没有量过的一项：判断一个 parameter 是不是 waiting root，要读类型里含它的各个未决 node。一个 parameter 出现在许多 node 的 operand 类型里、它所在的 part 又被许多次事件重新扫时，这一项可能超过线性。
      - 一个决定所生成的应用，按生成阶段的方向 unify（同 binder 规则），不按 7.6 的合并方向。
      - 在 11.3 的推断里（它也是 7.1 的尝试）：有 node 在等的期间，每次 unification 另把它的两个类型按 substitution 读一遍，花的是 unification 自己要读的大小；一个 node 在它进入时、被标记时、它等的某个 parameter 被绑定时被看一次；每个 final round 把 node 的表过一遍。
      - 每个决定沿记录下的包含关系往上走到它要标记的 node，中间越过已决定的 node（11.4）；带路径压缩，这些步数合起来接近线性（13.4 的族 8g）。它们计入「看过的 deferred node」。
      - kind 调用 `args ()` 的一次检查或 final round，花的是 node 的参数连同里面每个 node 写出来之后的大小。N 层嵌套的 node、每层的 kind 都读 `args ()` 时（concept 带下标的形式），各检查一次合起来是 Θ(N²)，一个把它们全读一遍的 final round 也是 Θ(N²)。它计入「读过的类型节点」；没有哪个族量它。
      - 备忘的一次查找，要与同一个 kind、同样 node 个数的每个被记住的答案比较。一个 kind 在 k 个 final round 里都被问到同样个数的 node 时（另一个 kind 每轮只回答一部分），它有至多 k 个被记住的答案，查找合起来是 Θ(k²) 次 key 的比较；这只随 final round 的次数增长，与副本一样。
  - 以上是论证。原型的快版本在 13.4 的十四个不带 node 的族和族 8 上数过操作（T14 (a)，`counts_t14a.txt`）：除上面说的族 11 的两项外，每条 constraint 的计数从 N = 100 到 N = 1000 都不增长。计时的闸门的实测在 13.4。
    - 计数只看得见被数的操作。族 12 的计数全是线性的，耗时却随 N 平方增长（N = 300 时 2.2 秒）：快版本每一轮都把全部 constraint 扫一遍来算 part（只有报错才用得上），而这次扫描没有被数。修正后 N = 1000 是 0.3 秒，这种扫描也进了计数。所以计时的闸门不能省，轮数随 N 增长的族（族 12：3N 或 5N 轮）要在其中。

## 9. 各段文本读成什么

「Main」指没有登记 map function；「CM」指 `Complex_Main`（登记了 `list`、`fun`、`prod` 的 map function）。
`G K :: 'a grp`、`M :: 'a mon`、`x :: 'a`、`b :: bool`、`S :: 'a grp set` 在用到处视为已声明。
两列的每一格都是实测的：「原版」是原版读出的 term，「新引擎」是原型的参考版本读出的 term（测试 theory 与读法文件见 13.3）。
- 每段文本都从带位置的源读（同 theory 里的文本一样），不是从 ML 字符串读：两者在 mixfix 常量外面有没有 position constraint 上不同（第 0 节），原版的读法会因此不同（4.3 第 18 条）。
- 写着「两种顺序」或用「/」分开两种顺序的行，两种顺序都测了。
- `Main` 上的格子在只镜像 `Main` 的基础 theory 上测；其余在镜像 `Complex_Main` 的基础 theory 上测。

| 文本 | 原版 | 新引擎 |
|---|---|---|
| `∀H :: 'a grp. x ∈ units H ∧ is_grp H` | 报错 | `∀H. x ∈ units (g2m H) ∧ is_grp H` |
| `λH :: 'a grp. units H`，Main | 报错 | `λH. units (g2m H)` |
| 同上，CM | `λx. units (g2m x)` | `λH. units (g2m H)` |
| `∀H :: 'a grp. units H = {} ⟶ H = G`，CM | `∀x. units (g2m x) = {} ⟶ g2m x = g2m G` | `∀H. units (g2m H) = {} ⟶ H = G` |
| `∀n::nat. sqrt n ≤ n - 1`，CM | `∀x. sqrt (real x) ≤ real x - 1` | `∀n. sqrt (real n) ≤ real (n - 1)` |
| `∀H. x ∈ units H ∧ is_grp H` / 对调 | 报错 / 读得出 | 都是 `H :: 'a grp`，`units (g2m H)` |
| `x ∈ units G ∧ is_grp G`，`G` 没声明，两种顺序 | 报错 / 读得出 | 都是 `G :: 'a grp` |
| `M = G` / `G = M` | `M = g2m G` / 报错 | `M = g2m G` / `g2m G = M` |
| `if b then M else G` / `if b then G else M` | 读得出 / 报错 | `if b then M else g2m G` / `if b then g2m G else M` |
| `M = id G` / `id G = M` | `M = g2m (id G)` / 报错 | `M = g2m (id G)` / `g2m (id G) = M` |
| `units (if b then G else M)` | 报错 | `units (if b then g2m G else M)` |
| `[M, G]`、`{M, G}`，Main | 报错 | `[M, g2m G]`、`{M, g2m G}` |
| `[M, G]` / `[G, M]`，CM | `M # map g2m [G]` / 报错 | `M # map g2m [G]`（与原版相同）/ `[g2m G, M]` |
| `[r, i, y]` / `[y, r, i]`（`r :: real`，`i :: int`，`y` 没声明），CM | `y :: int` / `y :: real` | `[r, real_of_int i, y]` / `[y, r, real_of_int i]`，都是 `y :: real` |
| `map units [G]`，Main / CM | 报错 / `map units (map g2m [G])` | `map units [g2m G]` / `map (λx. units (g2m x)) [G]` |
| ``units ` {G}``，Main / CM | 报错 / 报错 | ``units ` {g2m G}`` / ``(λx. units (g2m x)) ` {G}`` |
| `∀H∈S. units H = {} ⟶ H = K`，CM | `∀x∈S. units (g2m x) = {} ⟶ g2m x = g2m K` | `∀H∈S. units (g2m H) = {} ⟶ H = K` |
| `let H = K in …`、`map (λH. …) Gs`、`f (λH. …)`、`(λH. …) G`，CM | 同上，悄悄变弱 | `H :: 'a grp`；`g2m` 只在 `H` 遇到 monoid 位置处 |
| `∀H. units (id H) = {} ⟶ H = K`，CM，两种顺序 | `H :: 'a mon` / `H :: 'a grp` | 都是 `H :: 'a grp` |
| batch：`units (id G) = {}` 与 `inverse n = z`（`n :: nat`，`z :: real`） | 报错 | `units (g2m (id G)) = {}` 与 `inverse (real n) = z` |
| `is_grp R`（`R :: 'a rng`，只有 `r2m`） | 报错 | E1 |
| `(x::real) = 2 ∧ x ≤ card A` / 对调，CM | `x :: real` / `x :: nat` | 都是 `x :: real`，`x ≤ real (card A)` |
| `(xs :: real list) ≠ [] ∧ hd xs ≤ card A`，CM | `xs :: real list` | 相同 |
| `definition f :: "real ⇒ real" where "f (x::real) = x + c0"`（`c0 :: nat`），CM | `f x = x + real c0` | 相同 |
| `(y::int)^2 mod (p::nat) = 0 ⟹ even (p::int) ⟹ y < p`，两种顺序，CM | `p :: nat`，`int p` | 相同 |
| `n < length xs ∧ (n::real) / 2 < 1`，CM | `n :: nat`，`real n / 2 < 1` | `n :: real`，`n < real (length xs)` |
| `(k::int) < length xs ⟹ xs ! k = y`，CM | `k :: nat`，`int k < int (length xs)` | E1，在 `xs ! k`：没有从 `int` 到 `nat` 的 coercion |
| `units (H :: 'a mon) = {} ∧ is_grp H` / `∀H. units (H :: 'a mon) = {} ∧ is_grp H` | 报错 / 报错 | 都是 E1，在 `is_grp H` |
| `∀H∈S. units (H :: 'a mon) = {}`，CM / Main | `∀x∈S. units (g2m x) = {}` / 报错 | `∀H∈S. units (g2m H) = {}`，`H :: 'a grp` / E0 |
| `map (λH :: 'a mon. units H = {}) Gs`（`Gs :: 'a grp list`），CM | `map (λH. units H = {}) (map g2m Gs)`，`H :: 'a mon` | `map (λH. units (g2m H) = {}) Gs`，`H :: 'a grp` |
| `∀M∈Ms. M A = 0 ⟶ M = N`（`em` 是到 `fun` 的 coercion） | `∀x∈Ms. em x A = 0 ⟶ em x = em N` | `∀M∈Ms. em M A = 0 ⟶ M = N` |
| `M A = 0 ∧ M ∈ Ms` / 对调，`M` 没声明 | 报错 / `em M A` | 都是 `em M A = 0 ∧ M ∈ Ms` |
| `map (λM. (M A, M)) Ms`（`Ms :: 'a msr list`） | `map (λM. (M A, M)) (map em Ms)` | `map (λM. (em M A, M)) Ms` |
| `is_hom f ⟹ f (x * y) = f x * f y` / 前提与结论对调 | 读得出 / 报错 | 都读成 `hom_app f (x * y) = hom_app f x * hom_app f y` |
| `f f`、`f (f, f)`、`x = [x]`（`f`、`x` 没声明），有到 `fun` 的 coercion | 报错 | E6；`x :: 'a` 已声明时 `x = [x]` 是 E0（F4） |
| `x = {x} ∧ g x` / `g x ∧ x = {x}`（`pt :: point ⇒ point set` 是 coercion，`g :: point ⇒ bool`） | 报错 / 报错 | `pt x = {x} ∧ g x` / `g x ∧ pt x = {x}`，`x :: point` |
| `y = c ∧ on_other y`（例 7），以及另声明 `t2s :: tiny ⇒ small` 时 | 报错 | `m2b y = s2b c ∧ on_other (m2o y)` |
| `on_s (Q x)`（`Q :: 'a::cl ⇒ 'a`；`tb → ts`、`tb → tt`、`tk → ts`；`cl` 的实例有 `tk`、`tt`） | `on_s (k2s (Q x))`，`x :: tk` | 相同 |
| `i = inverse 2`（`i :: int`），CM | `real i = inverse 2` | 相同 |
| `z < 1 ∧ f z`（`f :: complex ⇒ bool`，`z` 没声明），CM | 报错 | E4：`real` 与 `rat` 都是 `complex` 之下、容许 `ord` 的极大的类型，要求给 `z` 写类型 |
| `0 < sqrt (n - 1) ∧ P_int n` / 对调，`n` 没声明，CM | `sqrt (real n - 1)` / `sqrt (real (n - 1))` | 都是 `sqrt (real (n - 1))`，`n :: int` |
| `0 < sqrt (n div 2) ∧ P_int n`，CM | `sqrt (real n / 2)`；声明 `n :: int` 后 `sqrt (real (n div 2))` | `sqrt (real (n div 2))`，`n :: int` |
| `(if b then p else q) = r`（例 10） | 报错 | `(if b then l1m2 p else l2m2 q) = kkm2 r` |
| `x = q ∧ x = r` / 对调（`q :: rat`，`r :: real`），CM | 报错 | 都是 E4 |
| `x = q ∧ x = r + 0` / `x = q + 0 ∧ x = r`，CM | 报错 | `x :: rat` / `x :: real` |
| `H = G ∧ H = R`（`R :: 'a rng`，`H` 没声明） | 报错 | E4 |
| `M1 = M2`（`M1 :: ('r, 'v) module`，`M2 :: ('r, 'w) module`，view 丢掉第二个参数） | 报错 | `module.group M1 = module.group M2` |
| `M = A1 ∧ M = A2`（同一个 view），`M` 没声明 / `M :: 'r group` | 报错 / 读得出 | E4 / `M = module.group A1 ∧ M = module.group A2` |
| `[G, M1, M2]` / `[M1, M2, G]`（同一个 view，`G :: 'r group`） | 报错 / 报错 | `[G, module.group M1, module.group M2]` / `[module.group M1, module.group M2, G]` |
| `∀n :: small. on_big n ⟶ n = c`，CM | `∀x. on_big (s2b x) ⟶ s2b x = s2b c` | `∀n. on_big (s2b n) ⟶ n = c` |
| `∀H. on_big (id H) ⟶ H = c`（`c :: small`），CM | `H :: big`，`H = s2b c` | `on_big (s2b (id H))`，`H :: small` |
| `map g ns`（`g :: real ⇒ real`，`ns :: nat list`），CM | `map g (map real ns)` | `map (λx. g (real x)) ns` |
| `case ns of [] ⇒ (0::real) \| n # _ ⇒ n`，CM | `… ⇒ real n` | 相同 |
| `∀n::nat. sqrt n ≤ n - 1 ∧ 0 < Suc n`，CM | `real (n - 1)` | 相同 |
| `(xs :: real list) ≠ [] ∧ g xs c`（`g :: 'b list ⇒ 'b ⇒ bool`，`c :: complex`），CM | `g (map complex_of_real xs) c` | 相同 |
| `(x::real) ≥ 0 ⟹ x ≤ card A ⟹ sqrt x ≤ sqrt (card A)`；`∀x. (x::real) ≥ 0 ⟶ x ≤ card A`，CM | `x :: real` | 相同 |
| `f x ∧ g y ∧ x = y`（`f :: tc ⇒ bool`，`g :: te ⇒ bool`；`tr → tc`、`tr → te`，`tc`、`te` 之上没有别的） | 报错 | E4：给 `x` 和 `y` 选的类型互相冲突 |
| 同上，另有 `tc → u1`、`te → u2` | 报错 | E4（第 12 节「改报成 E4」的规则；没有这条规则时是 E2） |
| `x = a ∧ x = b` / 对调（`a :: ra`，`b :: re`；`ra → cc0`、`re → cc0`、`k1 → ra`、`k2 → re`；`x` 没声明） | 报错 | 都是 E4（同一条规则的另一个方向；没有它时是 E3） |
| `f x ∧ g y ∧ x = y`（`f :: complex ⇒ bool`，`g :: ereal ⇒ bool`），在 `HOL-Library.Extended_Real` 上 / 把 `x` 写成 `x::real` | 报错 / 读得出 | E4 / `f (complex_of_real x) ∧ g (ereal y) ∧ x = y`，`y :: real`，与原版相同 |
| `0 < sqrt (hd ns - 1) ∧ P_int (hd ns)`（`ns` 没声明），CM | `sqrt (hd (map real ns) - 1)`；声明 `ns :: int list` 后 `sqrt (real (hd ns - 1))` | `sqrt (real (hd ns - 1))`，`ns :: int list` |
| `0 < sqrt (the_elem A - 1) ∧ P_int (the_elem A)`（`A` 没声明），CM | `sqrt (real (the_elem A) - 1)`；声明 `A :: int set` 后 `sqrt (real (the_elem A - 1))` | `sqrt (real (the_elem A - 1))`，`A :: int set` |
| `a = c` / `c = a`（`a :: ta`，`c :: tc`；coercion `a2b :: ta ⇒ tb` 声明在一个 parent 里，`b2c :: tb ⇒ tc` 在另一个里） | 报错 / 报错 | `b2c (a2b a) = c` / `c = b2c (a2b a)` |
| `on0 x` / `on0 y`（`x :: (nat, int) t2`，`y :: (nat, nat) t2`；coercion `v1 :: ('a, 'b) t1 ⇒ (nat, 'b) t0`，`v2 :: ('a, 'b) t2 ⇒ ('a, nat) t1`；`on0 :: ('a, 'b) t0 ⇒ bool`） | 报错 / `on0 (v1 (v2 y))`（4.3 第 19 条：推导出的复合只接受第二个参数是 `nat` 的 `t2`） | `on0 (v1 (v2 x))` / `on0 (v1 (v2 y))` |
| `on_u0 u`（`u :: (nat, int) u2`；coercion `w1 :: ('a, 'b) u1 ⇒ ('a, 'b list) u0`，`w2 :: ('a, 'b) u2 ⇒ ('a, 'b list) u1`） | 声明 `w2` 本身就报错（4.3 第 19 条） | `on_u0 (w1 (w2 u))` |
| `on_k0 z3` / `on_k0 z2`（`z3 :: k3`，`z2 :: k2`；依次声明 `c1 :: k1 ⇒ k0`、`c2 :: k2 ⇒ k1`、`c3 :: k3 ⇒ k2`、`d :: k2 ⇒ k0`） | `on_k0 (c1 (c2 (c3 z3)))` / `on_k0 (d z2)` | `on_k0 (d (c3 z3))` / `on_k0 (d z2)`（第 6 节） |
| `[n1, r, n2]`（`n1 n2 :: nat`，`r :: real`），CM | `real n1 # r # map real [n2]` | 相同 |
| `r # i # y # []` / `y # r # i # []`（`y` 没写类型），CM | `r # map real_of_int [i, y]`，`y :: int` / `y # r # map real_of_int [i]`，`y :: real` | 相同 |
| `Cons r (Cons i (Cons y Nil))` / `Cons y (Cons r (Cons i Nil))`，CM | 同上一行 | 相同 |
| `r # n # ns` / `n # r # ns`（`n :: nat`，`ns :: nat list`），CM | `r # map real (n # ns)` / `real n # r # map real ns` | 相同 |
| `r # ([i, y] :: int list)`，CM | `r # map real_of_int [i, y]`，`y :: int` | 相同 |
| `[G, M, G]`，CM | 报错 | `g2m G # M # map g2m [G]` |
| `f x ∧ P_real x ∧ x = n0`（`f`、`x` 没写类型，`n0 :: nat`；有到 `fun` 的 coercion） | `x :: real`，`x = real n0` | `f x ∧ P_real (real x) ∧ x = n0`，`x :: nat`，`f :: nat ⇒ bool` |
| `f n + k = r`（`n k :: nat`，`r :: real`，`f` 没写类型；有到 `fun` 的 coercion） | `real (f n + k) = r`，`f :: nat ⇒ nat` | 相同 |
| `M = H ∧ units (if b then H else G) = {}` / 两个合取项对调（`H` 没写类型） | `H :: 'a mon`，`units (if b then H else g2m G)` / `H :: 'a grp`，`M = g2m H` | 都是 `H :: 'a grp`：`M = g2m H ∧ units (g2m (if b then H else G)) = {}` |
| `(λH. units H = {} ⟶ H = K) K`，CM，pattern 模式 | 三个 redex；最外面的 binder 是 `'a mon`，参数是 `g2m K` | 只有用户写的那个 redex；binder 是 `'a grp`，参数是 `K` |

`HOL/ex/Coercion_Examples.thy`（在 `Main` 上，自带 map function 与 coercion `nat_of_bool`、`int`）：
- 下面各条是实测的：原型在镜像了这个文件的声明的 theory 上，把它第 62 行起的每个 `term` 各读一遍（48 行，其中 2 行与前面重复；default 模式每一行，pattern 模式三行）。原版的读法与真实文件里 `term` 命令的输出一致（抽查第 64、70、199 行）。
- 普通类型推断读得出的 10 行：完全相同（P2）。
- default 模式下 33 行两边相同（连 bound 名都相同），15 行不同，分两类：
  - **原版把 coercion 插在 mixfix 运算符上**（4.3 第 18 条），13 行：第 64、66、68、76、78、80、82、106、152、178、196、199、202 行。
    - 第 64 行 `True = (1::nat)`：原版 `((λuu. uu) ∘ (=) ∘ nat_of_bool) True 1`，新 `nat_of_bool True = 1`。
    - 第 196 行（`case_cons …` 里的 `n#is`）：原版 `((λuu. uu) ∘ (#) ∘ int) n is`，新 `int n # is`。
    - 第 199 行 `- (n + m)`：原版 `((λuu. uu) ∘ uminus ∘ int) (n + m)`，新 `- int (n + m)`。
    - 第 202 行（声明 `coercion_args uminus -` 与 `plus + +` 之后的同一段文本）：原版仍是第 199 行的读法，新 `- (int n + int m)`。
    - 运算符的第二个操作数需要 coercion 时两边相同（第 62 行 `(1::nat) = True`：`1 = nat_of_bool True`）。
  - list 的 5 行（第 70、84、110、125、129 行）现在两边相同（2026-12-03 去掉 `Cons` 规则之后重测）：例如第 70 行两边都是 `1 # map nat_of_bool [True]`。
  - **coercion 从数据移到函数上**（10.1 第 4 种），2 行：
    - 第 104 行 `map (λ x . x = (3::int)) [True]`：新 `map (λx. int (nat_of_bool x) = 3) [True]`；原版 `map (λx. x = 3) (map (λuu. int (nat_of_bool uu)) [True])`。
    - 第 138 行 `map ii nlist`：新 `map ((λuu. uu) ∘ ii ∘ int) nlist`（这个文件登记的 `fun` 的 map function 是用 `∘` 写的）；原版 `map ii (map int nlist)`。
- pattern 模式：
  - 第 88 行 `(λ x . x = (3::nat)) True`：新引擎留下用户写的 redex，binder 是 `bool`，参数是 `True`；原版的 binder 是 `nat`，参数是 `nat_of_bool True`。
  - 第 98、100 行（`bnn nb`、`bnn ab`）：新引擎没有 redex；原版留下 map function 的 redex。
- 文件开头那 6 个预期报错的测试没有重测（它们测的是声明的检查，原型用自己的 attribute 镜像声明）。

## 10. 今天读得出的文本，与过渡

### 10.1 读法会变的文本的种类

每一种都是普通类型推断读不出的 batch（P2）。
1. **带类型的 binder，第一次用在更一般的类型上**。写的类型现在成立，coercion 向外移。
   - 与 coercion 不可交换的运算含义改变：`nat`/`int` 上的 `n - 1`、`div`、`mod`；非单射 coercion 之下的 `=`。
   - 可交换的运算只是 term 变了（`1 / (real x + 1)` 变成 `1 / real (n + 1)`）；依赖旧 term 的 `by metis` 会失败（实测）。
   - bound 变量保留它写的名字，不再是 map function 的 `x`；按名字 `x` 引用它的证明脚本会坏。
2. **没写类型、类型来自上下文的 binder**（`∀n∈S`、`let`、`map (λn. …) ns`、作为参数的 λ、β-redex）：取上下文的类型，不再取第一次使用处的类型。
3. **没有声明类型、用在几种类型上的变量**：取 7.6 的类型，不再取第一次使用处的类型。
   - 写在后一次出现上、原来当作转换用的类型，现在是变量的类型（`n < length xs ∧ (n::real) / 2 < 1`）。
4. **coercion 从数据移到函数上**：`map g ns` 读成 `map (λx. g (real x)) ns`，不再是 `map g (map real ns)`。含义相同，term 不同。
   - binder 上写了类型的 abstraction 也一样：`map (λH :: 'a mon. units H = {}) Gs` 读成 `map (λH. units (g2m H) = {}) Gs`，打印出的 `H` 是上下文的类型 `'a grp`（P3）。
5. **coercion 移出多态常量**：`on_big (s2b (id H))`，不再是 `on_big (id (s2b H))`。
6. （list 不在其列：去掉 `Cons` 规则之后，测试里原版读得出的 list 文本，新引擎的读法都与原版相同，第 9 节。原版报错的 `[G, M]`、`[G, M, G]` 这类，新引擎读得出。）
7. **mixfix 运算符的操作数上的 coercion**（theory 里；4.3 第 18 条）：原版把它插在运算符上，新引擎插在操作数上。
   - `fun` 的 map function 能 β 化简时（`Complex_Main`），default 模式下两者是同一个 term。
   - 不能 β 化简时（`Coercion_Examples.thy` 用 `∘` 写的 map function）term 不同：`True = (1::nat)` 原版读成 `((λuu. uu) ∘ (=) ∘ nat_of_bool) True 1`，新引擎读成 `nat_of_bool True = 1`。
   - 给 mixfix 常量声明的 `coercion_args`，原版在 theory 里不起作用，新引擎起作用：声明 `coercion_args uminus -` 之后的 `- (n + m)`，原版仍把 coercion 放在 `uminus` 的操作数上，新引擎读成 `- (int n + int m)`。`Main` 与 `Complex_Main` 没有这样的声明。
8. **原版因为同批另一个命题失败而用第二算法读的命题**：现在各自按单独的情形读。
9. **term 的形状**：η-short 的 coercion，pattern 模式下插入不产生 redex，bound 名保留。
10. **报错变成读得出**。它不改变今天读得出的文本，除了一种情形：有多棵 parse tree、今天因为只有一棵通过检查而读得出的文本，可能变成「Ambiguous input」。
11. **读得出变成报错**：
   - 被原版第二算法压到自己所写类型之下的变量（`(k::int) < length xs ⟹ xs ! k = y`）：E1；
   - 一个变量上两个所写类型、其中没有最小的：E0；
   - 没有唯一答案（E4）或没有 fit 的候选（E2、E3、E5）而原版找到了读法的选择。
12. **靠路径连接的两个 head 之间的复合 coercion**（第 6 节）：原版用声明当时推导并固定下来的复合，新引擎按当前的声明沿路径走。
   - 读法不同，只在这两个 head 之间有两条不同的路的时候（第 9 节的 `on_k0 z3`）；两条路的结果相等本来就要由声明的人保证。

benchmark（miniF2F、PutnamBench）：带 `nat` 类型 binder、body 是实数值的命题属于第 1 种；在后一次出现上写类型的属于第 3 种。它们的 goal term 会变，所以在改写之前用原版推断读。

### 10.2 过渡期的开关

- **只有一个开关，只在一个函数里读**：stage −100 的检查。它用 `term_check'` 登记，从而认得自己的输出。

```ML
structure Engine_Output = Proof_Data (type T = term list option; fun init _ = NONE);

fun coercion_check ts ctxt =
  if not (Config.get ctxt Subtyping.coercion_enabled) then NONE
  else if Config.get ctxt coercion_legacy then
    (Type_Infer_Context.reject_under_legacy ctxt ts;
     let val ts' = Subtyping.coercion_infer_types ctxt ts
     in if eq_list (op aconv) (ts, ts') then NONE else SOME (ts', ctxt) end)
  else if (case Engine_Output.get ctxt of SOME us => eq_list pointer_eq (ts, us) | NONE => false)
  then NONE
  else
    let val ts' = Coercion_Inference.infer ctxt ts
    in if eq_list (op aconv) (ts, ts') then NONE else SOME (ts', Engine_Output.put (SOME ts') ctxt) end;
```

  - 跳过自己的输出是可靠的（实测）：同一 stage 内，循环把上一个检查返回的 (terms, context) 传给下一个，所以下一遍里本检查收到的正是自己的输出；同 stage 的另一个检查改了 batch 时，它照常再跑；这个 context 不会活过一次 `check_terms`。
  - 开关为 `true` 的分支在结果和开销上都与原版相同。
- **声明方式**：`Config.declare_option_bool ("coercion_legacy", \<^here>)`，不用 `Attrib.setup_option_bool`（后者会同时登记一个 attribute）。`etc/options` 里：`option coercion_legacy : bool = true for content`。
- **一段文本的设置从哪里来**，按这个次序：
  1. 它所在 theory 头部的 `options [coercion_legacy = …]`，或 `ROOT` 里的 `theories [coercion_legacy = …] T`。头部选项只作用于该 theory 的 body，不作用于它 import 的 theory，也不作用于 import 它的 theory（在 PIDE 下实测）。
  2. 否则是它所在 session 的 `ROOT` 的 `options`（批量 build；它们压过 `-o`）。
  3. 否则是进程的选项（`-o coercion_legacy=…`，再否则是 `etc/options` 的默认值）。
- **按构造成立的性质**：一个 theory 的文本怎样读，从不依赖它的祖先，也不依赖它 import 的顺序，因为没有 theory 能声明这个开关。
- `true` 原样调用原版的函数，报错也原样：不回退到新引擎。
- `Concept.thy` 什么都不声明。
- 不能用来设这个开关的地方：用户的 `$ISABELLE_HOME_USER/etc/preferences`（`isabelle build` 也读它，会波及用户对发行版 session 的 build）。

### 10.3 census

- **工具**：system option `coercion_census`（一个目录；空表示关）。设了之后，stage −100 的检查在每个普通类型推断读不出的 batch 上把两种推断都跑一遍（各自包在 `Exn.capture` 里），返回当前设置下的读法（所以 build 的行为不变），并为每个结果不同的 batch 往 `DIR/<session>/<theory>.census` 追加一条记录。
- **每条记录**：theory；命令的位置；两种结果连同类型（读法或报错的第一行），原版的结果还要印成能读回去的形式（每个 coercion 都写出）；两种推断各自的时间；以及类别：
  - `gain`（原版报错，新引擎读得出）与 `loss`（原版读得出，新引擎报错）；
  - `names`（α 等价，只是 bound 名不同）；
  - `changed`（其余）。每条 `changed` 记录另外列出：类型不同的 free 变量；两边「(常量, 实例类型)」多重集的双向差（登记的 coercion 和登记的 map function 里的常量不算，剩余类型变量的名字不计）。
  - 不在 pattern 模式时，两个结果先各做 `Envir.beta_norm` 再比较，这样 stage 0 会消掉的差别不产生记录。
- 记录在一个 `Synchronized` 锁之下追加（forked 的证明会并发地检查命题）；命令的位置取自 `Position.thread_data ()`；原版的读法印成能读回去的形式时，对它的变量开 `show_types`。
- parser 消歧时的检查会在同一位置产生好几条记录；那里的 `gain` 记录就是 10.1 第 10 种的候选。
- 第一次运行用 `skip_proofs` 能省多少，可以不 build、从以往 build 存下的命令计时估出来。
- **运行**（每一次都要作者下令；很重，放在 `systemd-run --user --scope nice -n 19 choom -n 1000` 下）：
  1. **第一次运行**：带 `-o coercion_census=DIR -o skip_proofs` build 本项目加载的发行版 session、本项目自己的 session、AFP、benchmark 的 theory。除了为新引擎写的 theory 和 session（它们自己设了 `false`），设置都是 `true`，所以没有任何已有文本的读法改变。
     - 它需要在 `src/Pure/Isar/toplevel.ML:641` 加一个合取项，放在一个只用于 census、从不发布的提交上：设了 `coercion_census` 时，顶层不跳过整个证明。这样 `skip_proofs` 只把终结性的证明步 `by`、`.`、`..` 换成 `sorry`。
     - 于是每个命题都被检查，包括结构化证明内部的 `have`、`show`、`obtain`，以及 `apply` 脚本和 method 解析的每个参数。
  2. **第二次运行**：对每个有记录的 session `S`，带 `-o coercion_legacy=false -B S` build（即这些 session 及其全部后代）。
     - 先做发行版；发行版的记录改写完之后才做 AFP。
     - 它的失败就是会坏的证明和文本。失败的 session 再用 `true` build 一次，以分出与 coercion 推断无关的失败。
  3. **第三次**：benchmark 命题在第一次运行里的记录。初步估计不需要 build，用阶段 0 的原型。
- **heap**：census 的运行 build 进别的 build 不读的 heap，之后删除。
- **census 漏掉什么**：
  - build 之外读的文本（经 Isa-REPL 或 PIDE 在运行时读的 term：AoA、Isa-Mini、交互式的 Sledgehammer）；
  - 不属于任何 session 的 theory，以及第一次运行没列的 session；
  - 因为所依赖的 theory 或 session 由于别的原因失败而从未处理的 theory；
  - 不弄坏任何证明的含义改变；
  - 由一条已记录的改变引出的后续改变（没写类型定义的常量的类型等），它们只在弄坏东西的地方显现；
  - 带 `skip_proofs` 时，`rule_tac` 一类 tactic 在终结步里读的字符串；这种损坏在第二次运行时出现。
- **census 决定什么**：默认值翻转之前要改写哪些文本，以及何时可以翻转和删除。它不决定新文本是否由新引擎读。每条 `loss` 记录同时是对引擎的一次检验：要么是设计意图中的报错，要么是要修的缺陷。

### 10.4 用户怎样处理读法变了的文本

- 把想要的读法写出来。
  - 第 1 种的旧读法是把 coercion 放在叶子上：就写在那里，`real n - 1`，或把类型写在叶子上，`(n :: real) - 1`。
  - 写在复合项上的类型 `(n - 1 :: real)` 给出新读法 `real (n - 1)`。
  - 给变量声明另一个类型（`fixes x :: real`、`∀x::real`）改变的是命题，不只是 term。
  - 写在没声明变量上的类型就是它的类型。要转换这样的变量，写出 coercion（`real n`），或者先声明变量（`fixes n :: nat`），此后 `(n::real)` 才是转换。
- 对匹配旧 term 的证明：`of_nat_diff`、`of_nat_add`、`map_map`、`o_def`，或把 term 照旧读法打印的样子写出来。
- **本项目的改写规则**：一条 census 记录的改写办法是把原版的读法写明，原版插入的每个 coercion 都写在它的位置上（后面的步骤按名字引用 bound 变量时，连原版的 bound 名一起）。这样的文本普通类型推断就读得出，所以两种设置下都读成原版的 term（P2）。

### 10.5 过渡步骤与终态

终态只有新引擎（第 1 节第 6 条）。开关和 census 的用途是找出读法会变的文本，并在这些文本改写完之前保持每个 build 能过。

1. **TR1，阶段 1 发布引擎**，`coercion_legacy` 默认 `true`：任何 theory 的读法都不变。
   - 此后 `false` 只设在「TR1 之前没有读法」的文本上：每个用 concept 或点语法、或为新引擎写的 theory，在头部写 `options [coercion_legacy = false]`；本项目在 TR1 之后新建的 session，在它的 `ROOT` 里写 `options [coercion_legacy = false]`。
   - 已有的 session 的 `ROOT` 不设它，启动 PIDE 和 REPL 进程的地方也不设它。本项目在 TR1 时已有的 session 与发行版同样对待：TR2 列出它们的记录，TR3 改写，TR4 起才用 `false` 读。
   - 所以 TR1 靠「theory 头部的选项只对本 theory 生效」；它在 Isa-REPL 下必须先测（第 3 节第 10 条）。
   - 忘了写头部选项的 concept theory 得到的是 kind 的报错（11.7），不会被悄悄读成别的。
   - benchmark 的运行仍固定用 `true`（它们的 REPL 进程带 `-o`，它们的基础 session 的 `ROOT` 里写 `options [coercion_legacy = true]`），防的是误带的 `-o`。
2. **TR2，census 第一次运行**（作者下令）。
3. **TR3，改写**。类别为 `loss` 或 `changed` 的每条记录按 10.4 的规则改写；`names` 记录在它所在 theory 的后续步骤按名字引用那个 bound 变量时改写；`gain` 记录不需要做什么。
   - 发行版的 theory 在本 feature 的补丁里改写；AFP 的在本项目的 AFP 树里；benchmark 的命题在它们的文件里，每一条都用 `aconv` 核对给出原版的 goal term。
   - 然后在改写后的树上再做 census 第一次运行和第二次运行（作者下令）；重复到第一次运行只记录 `gain`、第二次运行只在 `true` 也失败的地方失败。
4. **TR4，默认值翻转**成 `false`；TR1 的固定设置去掉。带 `-o build_thorough` 重建（作者下令）。
5. **TR5，删除**：选项 `coercion_legacy` 及其 `etc/options` 条目；检查函数的 `true` 分支与 `Type_Infer_Context.reject_under_legacy`（它与登记表在一处，11.2）；`reason` 的 `Legacy` 一种；选项 `coercion_census` 与 census 的那个提交；`Subtyping.coercion_infer_types` 以及 `subtyping.ML` 里只有它用到的部分（两个算法和 `gen_coercion`）。
   - `subtyping.ML` 里保留：数据、attribute、`print_coercions`、以及引擎复用的东西（带 sort 的 unifier、`update_coerce_arg`、variance 的计算）。

在 TR4 之前，用 `true` 读的 theory 里 concept 类型由原版读（4.2 的失败现象照旧）；在 `Complex_Main` 上用 concept 或点语法的 theory 必须用 `false` 读。
TR1 之前写下的 concept theory 怎样对待还没定（第 3 节第 15 条）。

## 11. 给 dot_syntax 与 concept 记号的接口

### 11.1 需求

字段访问 `x.f`、按类型决定的记号、重载的形式，都要根据一个推断过程中才知道的类型来选一个 term；读法必须等于引擎对「把这个选择写明后的文本」的读法（R1）。
含 node 的 batch 必须只花一次推断。
dot_syntax 的所有者已批准的开销：常见形式约 0.95 到 1.2 倍；一个或多个互不相干的 D14 object 约 1.7 到 2.4 倍。

### 11.2 登记（Pure，`type_infer_context.ML`）

```ML
datatype decision =
  Decide of term         (*node 变成这个 term 作用于它的参数*)
| Refine of typ          (*把这个类型的一个新实例 unify 进 node 的类型，不决定*)
| Choose of term         (*同 Decide，但是按 kind 自己的次序选的；只用于 final round*)
| Wait;

type node = {head: term, typ: typ, args: unit -> term list};

type node_kind =
 {active: Proof.context -> bool,
  recognize: Proof.context -> term -> bool,
  examine: Proof.context -> {rigid: indexname -> bool} -> node -> decision,
  examine_final: Proof.context -> {rigid: indexname -> bool, batch: unit -> term list} ->
    node list -> decision list,
  report: Proof.context -> reason -> node list -> unit};

datatype reason =
  Undecided              (*这些 node 没定下来*)
| Legacy                 (*原版推断生效；只在过渡期，TR5 时删除*)
| Clash of term list;    (*只应用了 Choose 答案的一轮之后冲突；各 node 被选的 term*)

val add_node_kind: string -> node_kind -> Context.generic -> Context.generic;
```

- `active`：在 context 里查一下，从不遍历 batch。`recognize`：认一个 head（一个 `Const`，或列在该 kind 的表里的 `Var`）。
- `examine`：在不动点调用，答 `Decide`、`Refine` 或 `Wait`。
- `examine_final`：一次拿到该 kind 全部未决的 node（按 walk order），每个 node 一个答案：`Decide`、`Choose` 或 `Wait`。
- `report`：抛出该 kind 的报错；`reason` 说明是哪一种情形。（`reason` 在代码里声明在 `node_kind` 之前。）
- `Decide t`：node `h $ a1 $ … $ an` 变成 `Term.betapplys (t, [a1, …, an])`。要在比 `t` 声明的类型更特殊的类型上决定，就把那个类型写进 `t` 本身：两个引擎读的都是 `t` 的类型。
- `rigid` 说明哪些类型变量是固定的、不是 parameter。

**引擎给什么**（按构造）：
- `typ` 是 node 当前的完整类型 `T`（final round 里是在解出的副本上的；last check 里是最终的）。
- `args ()` 是 node 的参数在 E(C) 里的样子：内部每个已决定的 node 都写出来了；不含插入的 coercion，不含 marker。只在 kind 调用它时才计算。
  - 类型按当前的 substitution 读，parameter 保留；constraint 去掉；指向外层 binder 的 bound 变量保持原样（loose）；内部未决的 node 写成它的 head 作用于它的参数。
- `batch ()`：在 11.3 的推断里（它作为 7.1 的尝试运行时也一样）是当前 substitution 下的当前 batch；−100 时是插好 coercion 的解出的副本。调用方 kind 自己的 node 仍保留为 node；**每个别的 kind 的未决 node，其 head 换成一个 free 变量**：类型是该 head 当前的类型，名字由该 node 的 walk 序号得出，并且对 batch 和 context 是新的。
  - 两个引擎用同一个函数写出 `batch ()`（13.2 的 E(C) 写出函数）；在 −100，副本的 coercion 随后按 7.7 插入。
  - 写出的 batch 再经一次 `Type_Infer.finish`：parameter 被重命名但仍是 parameter（learning run 还能给它们赋值），constraint 去掉。尝试的 batch 与求解器第一个副本的 batch 因此相等，备忘答得上（原型实测）。
  - 所以 learning run 遇不到别的 kind 的 node。实测：`Var` 作 head 在 default 模式下报「Unbound schematic variable」，`Free` 作 head 读得出。
- node 按 walk order 给出；`report` 收到的也是这个顺序。

**kind 保证什么**（引擎不检查；ML 接口的使用者是可信的）：
- `examine` 没有状态。在类型 `T`、参数 `as` 上给出的决定，在 `T` 的每个实例上、在 `as` 的每一种「内部有更多 node 已决定」的形式上都相同，只要文本仍有读法。`Decide` 与 `Refine` 只添加在每一种仍然可能的读法里都成立的东西。
- `examine_final` 没有状态。它可以在 `batch ()` 上跑检查（learning run）。`Decide` 表示类型把这个 term 唯一确定了；`Choose` 表示是 kind 自己的次序选的。
- 所选的 term `t`（`Decide`、`Choose` 给出的）要满足下面的条件；它们是 11.8 第 1 点（R1 的论证）的前提：
  - `t` 的类型是 head 的类型（prepare 之后）的实例。
  - `t` 里面没有带 `coercion_args` 条目的常量。
  - 它把 node 的每个参数最多用一次。
  - 还有两句没有定下：「每个参数恰好用一次」（连同它的例外）与「`t` 里面没有活动 kind 认得的 head」。第 2 节第 19 条取了它们，但它们容不下 concept 的记号，重新打开了（第 3 节第 16 条）。
- 两种答案都不依赖 `coercion_enabled`。
- 把参数里的 parameter 重命名，`examine_final` 的答案不变。
- 依赖 node 参数之外的 term 的决定，只由 `examine_final` 作出（它看得到 batch）。

引擎检查的只有一条保证，而且只在 −100：在最终类型上，`examine_final` 对每个已决定的 node 答一个与当初的决定 `aconv` 的 term（last check，11.6）。
- 这一条成立与否，还取决于 final round 之后引擎怎样解原状态：在副本上作出的 `Choose`，它遇到的最终类型在 waiting part 里可以与副本的不同。

没有 kind 是 `active` 时，本节的东西一概不运行，生成阶段也不查任何 head。

### 11.3 stage 0：能处理 node 的推断

- `Type_Infer_Context.infer_types` 仍是原来的函数，不检查任何 node。检查之外的调用者（concept 在 −200 的那一步等）继续调用它。
- 能处理 node 的推断是 `type_infer_context.ML` 里另一个函数（名字待作者定）。stage 0 的标准检查调用它；没有活动的 kind 时它调用 `infer_types`，与今天完全一样。
- 它是普通类型推断的那一遍 walk；被认出的 node 在它的参数推断完之后检查。
- 一次检查之后仍未决的 node（答的是 `Wait` 或 `Refine`），按它在这次检查时的类型 `T` 里的 parameter 放进一个 waiting index（按 parameter 查「哪些 node 在等它」的表）。
  - 其中一个 parameter 被绑定时（它自己的 `Refine` 绑定的也算），或者它因为参数内部的 node 被决定而被标记时，再看它一次；只有它被标记了、或 `T` 变了，才再检查（11.4）。
  - 有 node 在等的期间，每次 unification 之前要把它的两个类型按 substitution 读一遍，才知道哪些 parameter 会被绑定（P11）。
- `Decide`、`Choose`、`Refine` 都是把一个新实例 unify 进 `T`，新实例在前：`Decide`、`Choose` 是 `t` 的类型的新实例，`Refine` 是 `U` 的新实例。在普通 unification 下这正是 E(C) 生成的约束。
- walk 结束时还有未决的 node，就按 11.5 的规则做 final round，直接在当前 substitution 上（普通类型推断没有 choice step，不需要副本）。
- 某个 final round 里每个答案都是 `Wait` 之后仍未决的 node 交给 `report`；作为 −100 的尝试时算失败。
- 它放在本 feature 里、在 Pure 里，因为记号在关着 coercion 时也要决定（`Concept.thy` 在 `Main` 上）。

### 11.4 在 −100：新引擎内部的 node

- **生成**：被认出的 head 得到它 prepare 后的类型 `T`；它的应用照常生成（7.3），head 的 coercion 许可决定每个 operand 处是 subtype constraint 还是等式。引擎记下这个 node、作用域里 binder 的类型、它的 walk 序号、以及参数里包含它的最近的那个 node。
  - binder 的类型是给「所选的 term 里带 loose `Bound`」用的（第 3 节第 16 条 (A)）：生成它的应用时要知道这些 `Bound` 的类型。原型还没有记它。
  - node 的 head 的条目只管每个 operand 本身那一处（carrier 的 `-` 使它的 object 那里是等式）；operand 内部按 node 自己所在位置的许可生成。
    - 这与 E(C) 一致：在 E(C) 里 operand 位于所选的 term 之下，而所选的 term 里没有带 `coercion_args` 条目的常量（11.2）。
    - 这是对 7.3 的例外（7.3 把 head 的条目传进整个 operand），只对 node 的 head 成立。
    - 例（原型实测）：`dot_f` 的 object 带 `-`，`prd (dot_f (if b then G else M))`（`G :: 'a grp`，`M :: 'a mon`）读成 `prd (mf (if b then g2m G else M))`，coercion 插在 object 里面。若 `-` 传进整个 operand，这段文本是 E0，而它的 E(C) 读得出。
  - **同一个 head 可以有好几个 node**：concept 会把含未决 placeholder 的结构 term 抄一份，于是同一个 placeholder `Var`（同一个 indexname，prepare 后同一个类型）是几个应用的 head。node 按「应用」计，不按 head 计；walk 序号、备忘、标记都不得假设一个 head 只有一个 node。
- **等待**：只出现在 `T` 的结果部分的 parameter，在 node 未决期间使它们所在的 part 等待。
  - 「只出现在结果部分」相对 node 自己的类型而言：出现在这个应用的类型里、而不出现在它任何一个 operand 被期待的类型里的 parameter。node 的结果在别处被用到，不妨碍它是 waiting root。
  - 没有覆盖的情形：head 的类型本身是一个 parameter，而 context 里有到 `fun` 的 coercion。
- **何时检查一个 node**：在 forced step 的每个不动点、下一个 choice step 之前，检查每个满足下面条件的未决 node：`T` 里除上述 parameter 之外的每个 parameter，都不出现在任何剩余的 subtype constraint 里，也不在任何 waiting part 里。
  - 这是 dot_syntax 的 D15 和 concept 的要求，由引擎对每个 kind 统一执行。
  - 例：`(λt. t.ih) ns`，`ns :: nat list`。object 的类型是 `?c list`，还剩 `nat <: ?c`，所以不检查；C1 给 `?c := nat` 之后才在 `nat list` 上检查这个字段。
  - 一个 node 只在自上次检查以来 `T` 的某个 parameter 被赋值了、或它被标记了的时候才再检查。
  - 标记：一个 node 被决定时，引擎沿记录下的包含关系（越过已决定的 node，带路径压缩）找到参数里包含它的最近的未决 node，标记那一个。
  - 一个不动点上的各个决定一起应用。
  - 只在求解器自己的不动点检查：fit trial、步骤 2b 的试探、final round 的副本里都不检查（副本不带未决的 node，11.5）。
- **`Decide t`**：node 换成 `Term.betapplys (t, args)`，参数不带这个 node 自己的 operand marker；引擎在它的位置上生成这个显式应用按 7.3 会生成的约束：`t` 取一个新实例，每个 operand 得到 `t` 的 head 的许可所允许的 constraint（带新 marker）；应用的类型与 node 的结果相等。
  - node 自己的 operand constraint 留着，只去掉它们的 insertion point，所以没有 operand 会被转换两次。
  - 参数不重新生成（它们已经生成过，带着自己的 marker 和内部的 node）：生成的是 `t'` 作用于各参数的占位，每个占位是一个类型为该参数已生成类型的 free 变量；写出 batch 时再把参数放回去。
    - 写出 batch 时先把参数放回去，再把 marker 变成 coercion，这样 7.7 作用在参数本身上。
    - 例（原型实测）：`dot_mem fs (λn::nat. n)`（`fs :: (nat ⇒ real) list`）读成 `mem fs (λn. real n)`，与它的 E(C) 是同一个 term。次序反过来时得到 `mem fs (λx. real ((λn. n) x))`：多一个 redex，bound 变量的名字也丢了。
  - `t'` 是 `t` 把每个不是 parameter 的类型变量换成新 parameter 的结果（这就是「新实例」）；这些 parameter 不计入 7.4 的个数防护（决定的次数不超过 node 的个数）。应用所在位置的 coercion 许可是 node 的。
    - 例（原型实测）：`bsel (dot_mem xs r)`，`bsel` 的参数带 `-`，`xs :: nat list`，`r :: real`。node 所在位置不许插 coercion，所以所选的 `mem` 的应用里也不许：E0，与它的 E(C) `bsel (mem xs r)` 相同。
  - 「应用了 `Decide` 之后冲突」（11.5 第 3 步）指：生成这些应用时、或紧接着的 forced step 里的任何冲突；E6 原样通过。
  - 为什么生成约束而不是把 `T` 与 `t` 的类型 unify：`x.mem r`（`x :: nat list`，`r :: real`，`mem :: 'a list ⇒ 'a ⇒ bool`）读成 `mem (map real x) r`，与 E(C) 相同；unify 会强迫 `'a = nat` 而失败。
- **`Refine U`**：把 `U` 的一个新实例 unify 进 `T`，新实例在前。
  - `T` 已经是 `U` 的实例时，`T` 的 parameter 一个也不被赋值，node 不因此再被检查。次序反过来时，`T` 的 parameter 被改名成新实例的，kind 每次都答同一个 `Refine` 的 node 就会被无休止地再检查（原型实测：改之前这样的 kind 不终止）。
- 然后 forced step 再跑，求解继续。链 `p.f.g` 是一次求解。

### 11.5 final round

final round 开始于：−100 处再没有别的可走而还有未决的 node；stage 0 处 walk 已完成而 waiting index 里没有可检查的了。两个引擎用同一条规则：

1. **被检查的状态**：在 −100，是状态的一个副本，用 7.6 的全部步骤解到底（未决 node 的结果当作普通 parameter）。副本的求解报错时，那个错误就是这个 batch 的错误；不检查任何 node，不做 learning run。在 stage 0，是当前的 substitution。
2. **调用**：对每个有未决 node 的活动 kind 调用一次 `examine_final`，给它按 walk order 的全部 node。各次调用看到同一个状态，所以调用的先后无关。
3. **应用什么**：只要有任何一个答案是 `Decide`，就把所有 `Decide` 一起应用到原状态上，`Choose` 全部丢弃。否则把所有 `Choose` 一起应用。
   - 应用了 `Decide` 的一轮之后 forced step 冲突：引擎自己报 E7（这些答案声称是类型决定的）。
   - 只应用了 `Choose` 的一轮之后 forced step 冲突：引擎不自己出文本，而是以 `Clash` 调用答案被应用了的各 kind 的 `report`，给它这些 node 和各自被选的 term，由 kind 报错。
4. **然后**：forced step、examination、choice step 继续。下一个 final round（如果有）解一个新的副本。
5. **没有答案**：每个答案都是 `Wait` 的 final round 以 `Undecided` 调用 `report` 告终（E7）；在 7.1 的尝试里它算失败。开着 coercion 时没有 node 会未决地离开 −100。

- 每个 final round 至少决定一个 node，所以 final round 的次数不超过 node 的个数。
- 一轮里回答多少个 node 是 kind 自己的策略：dot_syntax 用一次 learning run 回答它全部的 D14 node；concept 的 kind 在副本的类型能唯一确定候选时答 `Decide`，否则不回答，由它的 `report` 报错（第 3 节第 5 条）。
- **备忘**：在 −100 的一次检查内（含 7.1 的尝试），引擎记住 `examine_final` 的每个答案及其 key：kind；各 node 的 head 与类型；该次调用实际取用了的每个惰性参数的值。
  - key 先化成同一种形式：对各 node 的类型、head 和取用了的 `args ()` 的值调用一次 `Type_Infer.finish`，它代入 substitution、去掉 `_type_constraint_`、并把 parameter 按第一次出现的次序重命名。
  - `batch ()` 的值本来就是这种形式（11.2），所以它原样记进条目，不再经 `finish`；只在 key 的其余部分相等时才拿它来比较。
  - 之后的一次调用，只取用「被记住的那次调用取用过的」惰性参数来形成它的 key；它的 key 与记住的 key 相等（`op =`）时，直接取记住的答案。
  - key 里还有 node 的个数；head 带着按 substitution 读出的类型；`examine_final` 的每次调用都经过备忘，last check 的也是。
  - 它不改变任何读法。它的用处：尝试里做过的 learning run，求解器不必再做一次。
  - 尝试没有冲突地走到一个 final round 时，求解器的第一个副本的类型就是尝试的类型（在 parameter 重命名的意义下；论证：约束全都作为等式成立时，choice step 赋的值就是 unification 赋的值），所以备忘答得上求解器的第一个 final round。
- 例（一个 kind）：`(λt. t.xpos) (mk k) + r`，`mk` 是重载的（`mkP :: int ⇒ point`，由 stage 0 的 adhoc overloading 解析），`xpos :: point ⇒ int`，`r :: real`，CM。
  - 尝试：walk 把 `+` 的实例与 node 的结果、`real` unify，没有冲突；它的 final round 跑 dot_syntax 的 learning run，把 `mk` 解析成 `mkP`，object 是 `point`，决定是 `xpos`；它的结果 `int` 与 `real` 冲突，尝试失败。
  - 求解器：node 所在的 part 等待，没有别的可走；final round 解一个副本，副本的 batch 与尝试的相同（重命名意义下），备忘答 `xpos`，不再跑 learning run。
  - 在原状态上，这个决定生成 `?t <: point` 和结果 `int`；C1 给 `+` 的实例 `real`，coercion 落在 `+` 的 operand 上。读成 `real (xpos (mkP k)) + r`。
- 例（两个 kind）：`(λt. t.val) (mk k) * y`，`val :: point ⇒ real` 是 D14 的字段，`*` 是一个会答 `Choose` 的 kind 的 node（原型里是 T11 的 stand-in；concept 的 kind 现在不答 `Choose`，这时它不回答，结果相同），类型分不开它的候选。
  - 两者走到同一个 final round。dot_syntax 答 `Decide val`（learning run 之后），另一个 kind 答 `Choose`；只应用 `Decide`。
  - 下一个不动点上 `*` 在 `real ⇒ real ⇒ real` 上被检查，按类型定成 `times`。
  - 这段文本不需要 coercion，所以它由尝试（7.1，也就是 11.3 的那一遍 walk）读完：同时有 `Decide` 与 `Choose` 的这一轮发生在 walk 里，求解器不运行（原型实测）。

### 11.6 结果与 last check

- 结果是引擎在自己最终状态上的插入（7.7），然后 `Type_Infer.finish`。没有第二次推断。
- **last check**：对每个 kind 调用一次 `examine_final`，给它全部已决定的 node（在最终类型上）。每个答案必须是带相同 term（`aconv`）的 `Decide` 或 `Choose`，否则 E7。
  - 在副本上作出的 `Choose`，如果原状态后来把 waiting part 解成了别的样子，可能通不过：那是 E7，一个报错，从不是另一种读法。
    - last check 恰好在 11.2 里「引擎检查的那一条保证」不成立时拒绝（保留 last check 的决定：第 2 节第 8 条）。
    - 遵守 11.2 其余保证的 kind 上，还没有找到使它不成立的文本：按类型 unify 来决定的 kind，在副本上作出的 `Choose` 被应用到原状态之后，最终类型总是所选候选的类型的实例。T11 的「一次 last check 的拒绝」因此用一个故意违背 11.2 保证的 stand-in kind。
  - last check 只在 −100 的求解器里做；11.3 的推断和 7.1 的尝试没有副本，不做。
    - 所以一个违背 11.2 保证的 kind，可以让同一段文本单独时读得出（由尝试读），与一段不相干的、需要 coercion 的 term 同批时却报 E7（原型实测，用上面那个 stand-in kind）。kind 是可信的，引擎不为此多做一次检查。
  - last check 里的 `batch ()`：这次调用问到的 node（这个 kind 已决定的全部 node）仍写成 node，即它的 head 作用于它的参数，node 自己各 operand 处的 coercion 照插；别的 kind 已决定的 node 写成它们的决定。
    - 与 final round 里是同一条规则：`batch ()` 把这次调用问到的 node 保留为 node。
    - 例（原型实测，stand-in 的 learning kind 改成每次都跑 learning run，即 11.8 里 dot_syntax 的做法）：`(λt. ldot_xpos t) (mk k) + r`。若 last check 的 `batch ()` 把这个 node 写成它的决定 `xpos`，learning run 在 batch 里找不到自己的 head，答 `Wait`，这段文本就成了 E7；保留为 node 时读成 `real_of_int (xpos (mk k)) + r`。
    - 这种 kind 在 last check 里要再跑一次 learning run（上例共两次：尝试一次，备忘供给求解器的 final round，last check 一次）。

### 11.7 原版推断下（只在过渡期）

开着 coercion 且开关为 `true` 时，含活动 kind 的 node 的 batch 是错误：检查函数以 `Legacy` 调用每个这样的 kind 的 `report`，由 kind 给出全部文本（说明要用哪个选项、怎样设）。关着 coercion 时，stage 0 在两种设置下都照常服务。

### 11.8 R1、开销、与两个使用方的对应

**R1 是论证出来的，不是按构造成立**。论证的要点：
1. 全部决定作出之后，状态里的约束就是 E(C) 的约束，外加各 node 自己的约束，后者不增加任何东西。
   - 这一点靠 11.2 对所选的 term 的保证。
   - 每个参数只生成一次，而且在决定之前，所以它在 E(C) 里要恰好出现一次：bound 变量恰好出现一次的 redex，生成的约束与它 β 收缩之后的相同；一次都不用的参数不在 E(C) 里，它的约束却留在状态里。「恰好一次」及其例外还没定下（第 3 节第 16 条）。
   - 所选的 term 里没有带 `coercion_args` 条目的常量时，参数才是按 E(C) 给它的许可和 operand 规则生成的。
   - 所选的 term 的类型是 head 的类型的实例，所以每个 node 自己的约束在 E(C) 的每个解上都能满足。
   - 所选的 term 里没有 node 时，E(C) 里才没有「被引擎当作普通 term 的 node」。这一句也还没定下（同上）。
2. forced step 是汇合的（7.5）。
3. 对不动点处的决定：在决定之前做的 choice step 是在 waiting part 之外做的；它没看到的约束是已决定的 term 的 operand constraint，每一条都是在 object 已选定的值之上的上界，这样的上界不改变已取的最小值或最大值（条件同 P6）。
4. 对 final round 的每个答案（不用 kind 的保证，所以学到的决定和 `Choose` 都覆盖）：final round 只在 C1 到 C3 在 waiting part 之外什么都选不出时开始，所以答案所约束的每个 parameter 都在一个还没做过任何 choice step 的 waiting part 里，或在一个没有 typed bound 的 part 里。

已知论证不成立的情形，结果都是报错，从不是另一种读法：P6 的条件不满足处；候选之间共享结构不同的 kind；被 last check 推翻的 `Choose`。
- **第 3、4 点与上面这一句已知不成立**（2026-12-03 实测：有文本读成与 E(C) 不同的读法而不报错）。作者已定放宽 R1（第 1 节第 12 条）；11.1 与本节的文字等设计稿第 6 节重写并评过之后再改。

**审计**：测试 T11 把 E(C)（每个 node 都写明）经引擎重读并用 `aconv` 比较；dot_syntax 重建时在它的语料上重复这件事。
- E(C) 里每个已决定的 node 写成所选的 term（类型全换成 `dummyT`）作用于原来的参数。kind 若在比声明更特殊的类型上作决定，这种写法会丢掉那个类型（stand-in 都在声明的类型上决定；第 3 节第 9 条）。

**含 node 的 batch 的开销**：
- 一次推断（尝试；或尝试走到冲突为止加一次求解）；
- 每个决定：按它的应用长度生成一次约束；
- 每个 final round：解一个副本，每个有未决 node 的 kind 调用一次 `examine_final`；对 dot_syntax 是每个 final round 一次 learning run，管它全部的 D14 node。
- 备忘使尝试里做过的 learning run 管到求解器的第一个 final round（副本的类型与尝试的类型在重命名意义下相同时）。

| dot_syntax 今天 | 在本 feature 上重建之后 |
|---|---|
| functor `Coercion_Inference(val observed val learning)` 及其三个实例 | 没有了：只有一个引擎 |
| hook `observe` | 最终的 substitution（11.6） |
| hook `carrier` | 没有了：carrier 就是 kind 认出的 head，一个带 `coercion_args` `- -`（payload 与 object 都带 `-`）的普通多态常量 |
| hook `tolerate_weak`、`learn`；第二算法里的 learning run；等待的字段；`REDECIDE`；推迟的重跑 | waiting part 与不动点处的 examination（11.4）；final round（11.5） |
| hook `explain` | 求解的报错指明用户的 term；kind 的 `report` 给出规则的文本 |
| D13（一个 node 要等另一个可能改变它的 object 的 node）、D15（一个 node 在不含它的字段解出的类型上决定） | 由等待规则和检查条件对每个 kind 统一保证 |
| D14（object 的类型要等 adhoc overloading 之后才知道） | 开着 coercion：在 −100 的 final round 里，由解出的副本上的 learning run 决定；learning run 在 `coercion_enabled` 为假之下跑，跑在已经插好 coercion 的副本的 batch 上（dot_syntax 的决定）。关着：stage 0 的 final round |
| learning 标志（它在 stage 1 以 `LEARNT` 结束 learning run，并标出在哪里记录 object 的类型） | 保留，是 dot_syntax 自己的；dot_syntax 的 kind 在它的 learning context 里不是 `active` |
| 修补 (2)：learning run 里每次 stage 0 推断之后、展开之前，记录 object 的类型 | stage 0 的推断里不需要 hook：dot_syntax 的 kind 构造 learning batch 时，把每个 carrier 的 head 换成一个新的 free 变量，并把这个 free 变量单独作为 batch 的又一个 term 追加上去。free 变量在整个 batch 里共用一个 parameter，所以 learning run 之后追加的那个 term 的类型就是 carrier 在最后一次 stage 0 推断之后的类型，即使某个 abbreviation 把 carrier 从主 term 里去掉了（这个机制已实测，见第 16 节的第三轮探针 L5；由 dot_syntax 重建时确认） |
| 被 last check 推翻的学到的选择被拒绝 | 11.6 的 E7 |
| `Dot_Field.decide`、payload、报错、打印 | 不变，是 dot_syntax 自己的（`examine` 就是在 `T` 的 object 部分上的 `Dot_Field.decide`；`examine_final` 是对它全部的 node 做一次 learning run 之后的同一个函数；`active` 是它的开关，在它的 learning context 里为假） |
| `Dot_Field.explicit`（一个 term 的 E(C)） | 推广到所有登记的 kind，放在 Pure 里 |
| 关着 coercion 时的标准引擎（Pure） | 11.3，在本 feature 里 |
| R1「结果是原版对 E(C) 的推断」 | 「结果是引擎对 E(C) 的读法」，论证加审计 |

concept 的记号：`recognize` 是在它的表里查 placeholder `Var`；`examine` 是在完整类型上匹配它的条目，用 anti-unification 答 `Refine`，对带下标的形式比较 `args ()` 里的结构 term；`examine_final` 只看类型（`Decide`），类型挑不出候选时不回答（第 3 节第 5 条）；`report` 是它的文本。它在 −200 的那一步调用 `infer_types`，后者保持不变。

## 12. 报错与工具

每个报错都以 `Type unification failed` 开头，同今天。每个都指明用户的 term（用 7.2 的记录），并以 Isabelle 通常形式的应用结尾。报错文本只在真正报错时构造，从不在 7.1 的尝试或 fit trial 里构造。

- **E0** 等式冲突：原版的文本（「Clash of types …」）；步骤 2b 的：`the types written on x, "real" and "rat", have no least one`。
- **E1** 没有 coercion：`no coercion from "_ rng" to "_ grp"`；对 operator：`operator not of function type`。
- **E2** 没有公共的上层类型：`no common supertype of "'a grp" and "'b set"`，带上给出下界的每个 term。
- **E3** 没有公共的下层类型：`no type of H fits all its uses`，然后列出每处用法。
- **E4** 没有唯一的选择：歧义（`the type of z is ambiguous: …`），或选择互相冲突（`the types chosen for x ("tc") and y ("te") leave no type for x = y`）。
- **E5** sort：`no supertype of "nat" of sort inverse`（及对偶）。
- **E6** 防护：`Coercion inference stopped: these constraints require types of unbounded depth`。
- **E7** deferred node：kind 的文本（`report` 的三种情形）；应用了 `Decide` 的 final round 之后的冲突；last check 的文本。
- **E2、E3 改报成 E4 的情形**：一个 E2，如果它有互相冲突的下界，并且这些下界全是 C2 或 C3 的同一轮赋的值；一个 E3，如果它有互相冲突的上界，并且这些上界全是 C1 的同一轮赋的值。它们说的是规则选出的类型，不是用户写的类型，所以报成「选择互相冲突」。
  - C1 的值作为下界彼此冲突，或 C2、C3 的值作为上界彼此冲突，是用户自己的文本里的冲突，保持原来的类别。
  - 「互相冲突的下界」指：被选中的 parameter 的那些 typed lower bound，各自与另外某一个的 head 之上（含相等）没有公共的 head。上界对偶（之下没有公共的 head）。
  - 「某一轮赋的值」指：这个界在 constraint 里写的是一个 parameter，它（或与它 unify 了的 parameter）是那一轮选中的。这一轮的 forced step 连带定下的类型不算。
    - constraint 只在读的时候代入 substitution，从不被它改写；F2 与 F3 由一条 constraint 造出的 constraint，取的是原来两侧里写着的参数类型（同 `Type_Infer.deref`，只看最外层），所以这个 parameter 一直写在那里。
  - 所以求解器给每个被选中过的 parameter 记下选中它的那一轮和那一步。
- 报错里列出的几项（相冲突的取值、有歧义的候选）按它们在文本里的先后排（7.2 的记录），不按 parameter 的编号：编号会随合并的方向变。
- 没有报错提到算法内部的步骤。以上文本是初稿，属于用户可见的文字。

工具：
- **`coercion_trace`**（configuration option，默认关）：对每个进入 7.2 的 batch 给一条 tracing 消息，含每个插入的 coercion、它作用的 term 及其两个类型；每个没写类型的变量被选定的类型以及是哪一步选的、由哪些 term 的界决定的；每个 final round 应用了和丢弃了哪些答案。
- **`print_coercions`**：另外显示每一项是登记的还是推导的（及其路径）、每个 map function 的 variance、`coercion_args` 表。
- **打印**不变：coercion 照它是的那个常量打印。想放一个 coercion 而不写出函数名，就把目标类型写在 term 上：`(n :: real) - 1`、`(G :: _ monoid)`。

## 13. 实现

### 13.1 文件（在私有树 `contrib/coercion/worktrees/Isabelle2026-coercion` 里）

| 文件 | 改动 | 规模 |
|---|---|---|
| `src/Tools/subtyping.ML` | signature 导出：数据的访问函数、带 `weak` 标志的 unifier、`update_coerce_arg`、`variance`、`coercion_infer_types`、报错辅助函数；去掉检查的登记；扩展 `print_coercions`。原版推断的代码在 TR5 之前不编辑 | 约 +40 / −5 行；TR5 时约 −750 |
| `src/Tools/coercion_inference.ML`（新） | 选项与检查函数；coercion 关系（闭包、表项、路径复合、带 sort 的候选 head、缓存）；持久的求解状态；步骤 2b；生成；forced step；choice step；参考版本的扫描代码（T14 用）；−100 的 final round 与备忘；插入；报错；census；trace | 约 2100 行 |
| `src/HOL/HOL.thy` | 在 `subtyping.ML` 之后 `ML_file` 新文件 | 1 行 |
| `etc/options` | `coercion_legacy`、`coercion_census`（TR5 时都删） | 约 8 行 |
| `src/Pure/type_infer_context.ML` | 导出那一遍 walk；`decision`、`node`、`node_kind`、`add_node_kind`；waiting index 与包含关系的标记；E(C) 的写出；能处理 node 的推断 | 约 350 行 |
| `src/Pure/Syntax/syntax_phases.ML` | stage 0 的标准检查改经能处理 node 的推断 | 约 3 行 |
| `src/HOL/ex/Coercion_Inference_Test.thy`（新），`src/HOL/ROOT` | 测试 | 约 1000 行 |
| `src/Doc/Isar_Ref/HOL_Specific.thy` | 手册 | 约 120 行 |
| `NEWS` | 一条 | 约 20 行 |
| `src/Pure/Isar/toplevel.ML:641` | 一个合取项，在只用于 census 的提交上，不进发布的补丁 | 1 行 |
| 有 census 记录的发行版 theory | TR3 的改写 | census 之前未知 |

### 13.2 复用

- 经 `subtyping.ML` 的 signature：数据及其访问函数、带 sort 的 unifier（求解器里两个 parameter 之间赋哪一个，由 7.6「合并的方向」给出：`unif` 的一种情形，方向由传入的比较决定）、`update_coerce_arg`、map function 的 variance 计算、`coercion_infer_types`（`true` 分支与 census 用，到 TR5 为止）、报错辅助函数。
  - 原版的 `gen_coercion` 不复用于插入：它靠匹配源类型重新推出 coercion 的实例（4.3 第 10 条），而不是用求解器的 θ。新的插入沿用它的结构。
- Pure：`Type_Infer_Context.prepare`、导出的 walk、`Type_Infer.finish`/`deref`/`mk_param`、`Proof_Context.def_type`/`arity_sorts`、`Sign.of_sort`、`Graph`、`Vartab`/`Inttab`、`Term.betapply(s)`、`Envir.beta_norm`/`eta_contract`、`Config.declare_option_bool`、`Proof_Data`、`Syntax_Phases.term_check'`、`Synchronized`。
- 从 dot_syntax 移进 Pure：`dot_field.ML` 的 waiting index、它的 E(C) 写出函数 `Dot_Field.explicit`、它的标准引擎的形状。

### 13.3 阶段（每个阶段自身可用）

0. **用户空间的原型，不需要 build**，连同开销闸门。
   - **0a，不含 node 的引擎**：一个 ML 文件，由一个建在原版 HOL 上的 theory 加载，用 `term_check'` 登记在 stage −101，受一个 configuration option 控制。它返回的 context 里 `coercion_enabled` 为假，所以原版在 −100 的检查对这个 batch 什么都不做。
     - 它要抄一份 `subtyping.ML` 和 `type_infer_context.ML` 没有导出的东西：原版带 sort 的 unifier（约 70 行）、`update_coerce_arg`（15 行）、普通类型推断的 walk（约 45 行，换上不构造报错文本的冲突动作）。
     - 原版的 coercion 数据没有导出，所以原型自己存一份它需要的声明（用它自己的 attribute 镜像）。
     - 经 isabelle-mcp 或 Isa-REPL 开发和测试。
     - **现状（2026-12-01）**：参考版本已写出，在 `contrib/coercion/prototype/`（`coercion_prototype.ML`；它自己的 attribute 是 `xcoercion`、`xcoercion_map`、`xcoercion_args`，开关是 `coercion_prototype`）。
       - 「参考版本」指：7.6 的每一轮都按定义对约束扫一遍算出来，不做增量维护；它就是 T14 (b)、(c) 要拿来对照的规格实现。
       - 它由两个基础 theory 之一加载：`Coercion_Prototype.thy`（镜像 `Complex_Main` 的声明）、`Coercion_Prototype_Main.thy`（只有 `Main`，不登记 map function）。
       - 已做：7.1 到 7.7 的各步（含步骤 2b、operator obligation、waiting part、按 7.6 的次序试候选的 fit trial、条件 3、个数防护、插入的形状、失败的一轮报类别最小的错误）；theory merge 之后的闭包；F3 沿路径逐步走（第 6 节；原型自己的数据只存声明的 coercion，不推导复合）；第 12 节「改报成 E4」的规则。
       - 它数这些操作，`coercion_prototype_trace` 打开时打印，测试经 `Coercion_Prototype.infer_counts` 取得：轮数、fit trial 的次数、条件 3 访问的 parameter 数、步骤 2b 的试探 constraint 数、创建的 parameter 数与上限。
         - 轮数、fit trial 的次数、步骤 2b 的试探 constraint 数、创建的 parameter 数在两个版本里相同。
         - 条件 3 访问的 parameter 数不同：参考版本对每个选中的 parameter 各走一遍它的 region，数的是这些 region 的大小之和；快版本每轮只把它们的并走一遍（族 13 上分别是 Θ(N²) 与 Θ(N)）。
         - 它不数自己过 forced step 的遍数。
       - **测试是断言**（`prototype_readings.ML`）：每段文本从带位置的源读，用原版和原型各读一遍，结果与同目录的记录文件 `readings_*.txt` 逐行比较，不同就报错。共 243 段文本、38 个记录文件；结果见第 9 节。
         - default 模式的每段文本另查五条性质，不成立就报错：
           - P2：普通类型推断读得出的，读法相同；
           - P10：检查在自己的输出上再跑一遍，结果不变；
           - P4：把合取、析取、`=`、`≠` 的两侧、`if` 的两个分支、list 与 set 字面量的元素全部调过来，读法相应地调过来；
           - P5：同批加一段不相干的、需要 coercion 的 term，读法不变；
           - P6：把给 free 变量选出的类型声明出来，读法不变。
           - 以个数防护告终的文本只查 P2（它在参考版本里要几秒）。
         - `Coercion_Prototype_All.thy` 引入 `Complex_Main` 镜像上的全部测试 theory；`Coercion_Prototype_R4_Main.thy` 与 `Coercion_Prototype_R4_Examples.thy` 在 `Main` 的镜像上，单独求值（原版不能把后者登记的 `fun` 的 map function 与前者的合并）。
         - pattern 模式的读法按结构报告每个 redex（binder 的类型与参数），因为打印会收缩 redex。
         - 第 13.5 节 T1 到 T10、T12 的文本都在其中，有三处不足：T3 只查「全部调过来」这一种排列；T9 比较的是报错的第一行，不单独断言类别；T12 的随机测试没做。
       - **变异检查**（`mutants.py`）：把 `coercion_prototype.ML` 改错一处，连同全部测试复制一份并给 theory 改名，所有副本在同一个 prover 会话里求值；副本里每个测试把结果写进文件，事后汇总。
         - 不改动的对照组全部通过；26 个变异体全部被断言抓到，没有一个是因为加载失败（其中针对 `Cons` 规则的两个，随那条规则在 2026-12-03 去掉，现在是 24 个）。各自被哪段文本抓到，写在 13.5 的变异清单里。
       - `Coercion_Prototype_Timing.thy` 不是测试：它把以个数防护告终的几段文本的时间与计数写进 `timing_guard.txt`。
       - `Coercion_Prototype_Gates.thy` 也不是测试：它量 13.4 的计时项（闸门 2，以及只记录的两项），每量一项就往 `timing_gates.txt` 写一行；闸门 2 有比值超过上限时以报错结束。
       - **快版本**（同一个文件里的第二个求解器，`coercion_prototype_solver = "fast"`；默认仍是参考版本）：7.5 的 worklist、7.6 的日志与维护的数据、合并的方向、ready set、waiting part 的标记都已做。
         - 它是一个只读了本文档与参考版本的 agent 写的，用来检验本文档能否单凭文字实现；它交回的缺口已写进 7.5、7.6、13.5。
         - 它的代码经过第 6 轮评审（`round6/JUDGE.md`）：没有发现读错的文本，F6 对照论文无误；测试与代码形状上的意见已照裁定改完。
           - 留给补丁的一条：求解状态的类型按「生成阶段」与「求解阶段」拆开（原型里两个阶段共用一个记录，求解器不用其中的 constraint 与 obligation 两个字段）。
         - T14 (b) 是 `coercion_prototype_check = "against_sweep"`，T14 (c) 是 `"rounds_by_sweep"`。全部 40 个测试在「快版本」「快版本加 (b)」「(c)」三种设置下的结果都与参考版本相同（`mutants.py` 的三个变体）。
           - 这比 T14 (c) 要求的强：每种设置都与参考版本记录下的读法和报错的第一行比较。
           - forced step 碰到不止一处冲突的文本上，两个版本可以报不同类别的错误（7.5）；同一个版本在 P4 检查调换过的文本上也可以，而那项检查比较的是报错的类别。所以这样的文本不放进记录文件。
         - 针对快版本的 26 个变异体全部被抓到（13.5）。
         - T14 (a)：`Coercion_Prototype_T14_Counts.thy`，族 1 到 7、9 到 15，计数写在 `counts_t14a.txt`；全部通过（族 11 的两项按 P11 的例外放行）。族 8 要 node。
         - F6 照 7.5 做了：论文第 3 节的双向搜索，加一张有序表。`Coercion_Prototype_Order.thy` 的文本分别走到搜索结束的每一种方式（两种重排、三种发现环的地方）。
         - 与本文档不同的三处：
           - 第一个 choice step 之前不跑 Tarjan 算法：从一开始每条 constraint 就经增量检查进入拓扑序。
           - head set 存成 list，没有存成一个 head。
           - 条件 3 的测试没有按 context 缓存。
         - 报错里各项的次序还取自 parameter 的编号，不是文本位置（第 12 节）。
       - coercion graph 的闭包、有没有到 `fun` 的 coercion、个数防护里与 batch 无关的那一项，随 context 的数据缓存：数据每变一次（声明、theory merge）最多算一次，不是每次推断都算。
       - 未做：T13；第 12 节的报错文本（现在只有粗略的文本，没有指明用户的 term）；`coercion_trace`（原型的 trace 只打印每一轮的 step 与选中的个数、以及计数）。
   - **0b，deferred node**：登记表和能处理 node 的推断作为 stage −1 的检查；11.4 到 11.6 做进 −101 的原型；用 stand-in 的 kind。
     - **现状（2026-12-02）**：两步都做完，各由一个只读了本文档与原型的 agent 写成；它们交回的缺口已写进 7.5、7.6、第 11 节、P11、13.4、13.5（报告在 `stage0b/REPORT_step1.md`、`REPORT_step2.md`）。
       - 第一步，参考版本：登记表（原型里是 structure `Node_Kinds`）、11.3 的推断（stage −1 的检查）、11.4 到 11.6、stand-in kind（`t11_kinds.ML`）与 T11 的测试（`Coercion_Prototype_T11.thy`：`readings_t11.txt` 里 31 段文本，R1 的审计全部 `aconv`）。
       - 第二步，快版本：它在自己的状态上处理 node（7.6 的 node 索引）；T14 (b)、(c) 扩展到 node；族 8 进了 T14 (a)。
       - 原样与快版本的三种设置下全部测试通过；不带 node 的 15 个族的计数与加入 node 之前逐字节相同。
       - 这部分代码经过第 7 轮评审（`round7/JUDGE.md`，2026-12-02）：五条标准都没有通过。裁定的改动（Part C、D、E）已全部做完，Part F 的探针都跑过（报告 `round7/REPORT_apply.md`）；会话随后自己重跑了全部测试，原样与快版本的三种设置都通过。裁判说这样就不需要再评。
         - 改掉的两处会读错或不终止的：所选的 term 的参数是 abstraction 而又要经 `fun` 的 map function 转换时，写出来带一个 redex、bound 变量丢了名字；kind 在 `T` 已经满足的情形下重复答同一个 `Refine` 时，三种推断都不停地重新检查这个 node。
         - 11.3 的推断有了 waiting index；node 的 head 的 `-` 只管 operand 本身那一处；`Decide`、`Choose` 只带 term（都在第 11 节）。
         - Part C 的两条已定（第 2 节第 19 条）；其中两句因 concept 的记号重新打开（第 3 节第 16 条）。
         - 探针与裁定不符的三处，都按探针写进了本文档：
           - 族 8i 是 2 个 final round，不是 1 个（尝试的与求解器的一起算，13.4）。
           - 族 8a 多一条 constraint：`q :: nat lnk` 外面的类型标注在 operand 内部，按 node 自己的许可生成。
           - 族 8e 关着 coercion 的计时（N = 125 到 1000，单次计时，机器当时不空闲）：改之后，开着 kind 与关着 kind 的耗时之比保持在 2.3 到 2.8（改之前随 N 从 3.8 升到 13）；两者都是 N 每翻一倍约 3 到 3.5 倍，不是裁定预计的 2 倍，关着 kind 的普通类型推断自己就这样增长。
         - 探针查出、已补的一处：R1 的审计函数原先在「读 E(C) 本身报错」时让错误漏出去，测试的结论文件没有写出（批量跑变异体时会被记成「没有运行」）；现在这种情形记成 R1 的失败。
       - 针对 node 代码的变异体共 36 个（参考版本 26 个，快版本 10 个）。第 7 轮加的九个各自单独跑过，都被所写的文本抓到（13.5）；其余 27 个在第 7 轮的改动之前全部被抓到，改动之后还没有重跑。
       - 全部变异体已重跑一遍（2026-12-03；第 2 节第 18 条的「现状」）。
         - 重跑时看到的一个缺口，没有补：计数类的测试、`position_types` 与 `readings_r4_definition` 在求解器报错时不写结论文件，所以 27 个变异体各有一到四个测试没有结论，都靠别的测试抓到。
       - 还没有做：11.1 已批倍数的计时（13.4 族 8）；所选的 term 带 loose `Bound`（第 3 节第 16 条 (A)）。
1. **引擎进补丁**，默认 `true`，带测试；只有为新引擎写的 theory 和 session 设 `false`（TR1）。需要在私有树里 build `HOL` 与 `HOL-ex`（作者下令）。
2. **census 的选项与那个提交**，然后 census 第一次运行（作者下令）。
3. **报错、`coercion_trace`、`print_coercions`、手册、`NEWS`**。
4. **deferred node**：Pure 的登记表与能处理 node 的推断、引擎在 −100 对 node 的处理、测试 T11；然后 dot_syntax 由它的会话在本 feature 上重建，concept 的记号登记它的 kind。
5. **改写**（TR3）。
6. **默认值翻转**（TR4）。
7. **删除**（TR5）。

### 13.4 开销闸门

进补丁之前（阶段 0）必须通过的是闸门 2 和 T14 (a)；按语料加权的闸门 1 在 census 之后判定；「引擎对普通类型推断」的倍数只记录（第 2 节第 10 条）。

**文本族**，每族取 N = 10、30、100、300、1000；都是大多数 term 需要 coercion 的文本：
1. N 个互不相干的合取项，每个需要一个 coercion。
2. 同上，但共用一个没声明的变量。
3. N 个混合类型项的左结合的和，最大的类型在最后。
4. `Complex_Main` 上 N 个混合元素的 list 字面量。
5. 嵌套 N 层的 `if … else if …`，分支类型混合。
6. N 个没声明的变量连成的链。
7. stand-in 的 concept 类型：10 个 head 的森林和 100 个 head 的森林，view 有保留、实例化、丢掉类型参数的，每个应用处都有 view。
   - 原型里的构造：每个 head 最多三个孩子的树；view 或保留两个类型参数，或把第一个换成 `nat`，或把第二个换成 `nat`。每个合取项是根上的常量作用在一个 head 为叶子的变量上，F3 沿路径逐步走到根。
8. N 个 stand-in kind 的 deferred node，分子族：
   - (8a) 深度为 d 的链；
   - (8b) k 个各需要一次 `Choose` 的独立组，数副本求解的次数；
   - (8c) N 个互不相干的 D14 形 node，数 learning run 的次数（每个 final round 一次）；
   - (8d) object 在自己结果所在 part 里的字段访问（`∀H∈Hs. H.parent ≠ H`）；
   - (8e) 不需要 coercion 的 D14 形；
   - (8f) 唯一的 coercion 来自学到的决定的 D14 形，数 learning run 的次数（一次）；
   - (8g) N 层嵌套的字段访问，在第一个不动点上从外到里全部决定；
   - (8h)、(8i) 是 (8c)、(8f) 换成「每次调用都跑 learning run」的 kind。
   - (8c)、(8e)、(8f) 和 dot_syntax 的常见形式对照 11.1 的已批数字来量；超过的报给作者（第 3 节第 11 条）。这几项计时还没有做。
     - (8c) 与 (8f) 的两种 kind 都要量（连同 (8h)、(8i)），直到第 3 节第 8 条的「last check 的开销」定下。
   - 原型里的构造与 T14 (a) 的实测（快版本，N = 100 与 N = 1000；全部计数在 `counts_t14a.txt`）：没有一项计数随 N 增长，每条 constraint 的计数之比最大 1.003。
     - examination 与 final round 的个数都把尝试（7.1）的算在内。
     - (8a) 写成合取的链 `x1 = q.nxt ∧ x2 = x1.nxt ∧ … ∧ on_real xN.lval`：N 个环节，4N + 2 条 constraint，每个环节在一个不动点上决定，没有 final round（examination 202 与 2002 次）。
       - 不写成嵌套的 `q.nxt.nxt…`：嵌套的链里每个 object 都是 carrier 的 operand，那里是等式，整条链几乎不生成 subtype constraint，没有「每条 constraint 的计数」可比。
       - 很长的「包含它的 node」的路径由 (8g) 来走。
     - (8b) 用「一次回答全部」的策略（第 3 节第 5 条）：k 个组在一个 final round 里答完，解 1 个副本。
       - 若用「每轮只回答一个」的策略，就是 k 个 final round，各解一个整个状态的副本：Θ(k · N)。
     - (8c)：1 个 final round、1 次 learning run。(8d)：1 个 final round。
     - (8e) 不需要 coercion，由尝试读完，求解器不运行。测试断言：1 次 learning run、尝试的 1 个 final round，每个合取项的 examination 数与看过的 node 数从 N = 100 到 N = 1000 不增长（300 与 3000 次 examination）。
     - (8f)：2 个 final round（尝试的一个；求解器的一个，由备忘回答）、1 次 learning run。
     - (8g)：`dot_lval (wrap (dot_lval (wrap …)))`，`wrap :: 'a ⇒ nat lnk` 使每个 object 的类型一开始就定了；另加 N 个各需要一次 coercion 的合取项。0 个 final round；看过的 node 是 799 与 7999，线性。去掉路径压缩时这一项是 10600 与 1006000（13.5 的变异）。
     - (8h)：1 个 final round、2 次 learning run（第二次在 last check，11.6）。(8i)：2 个 final round、2 次 learning run。
9. `y = c1 ∧ … ∧ y = cN ∧ on_other y`（例 7 的声明；一个 region 被 N 个选中的 parameter 共用）。
10. `(x::real) ≤ n1 ∧ … ∧ (x::real) ≤ nN`（`x` 没声明；步骤 2b 遇到 N 个相同的所写类型）。
11. 只用于 T14 (a) 的报错文本：`M = A1 ∧ … ∧ M = AN`，丢参数的 view，`M` 没声明，`Ak` 在 `('r, 'v) module` 与 `('r, 'w) module` 之间交替（一轮冲突，N 次单个试探）。
12. 一条 N 层的链在同一个 part 里，每一层在第一个 choice step 里把两个原先在拓扑序里无关的 parameter 关联起来；两种创建次序都测。
    - 它需要一个带 variance 的 head，并且有 coercion 进出它、使 F5 在它上面触发不了。原型用 stand-in：`'a vbox`，argument 是 covariant 的，有 `'a vsub ⇒ 'a vbox` 与 `'a vbox ⇒ 'a vsup` 两个 coercion；`mk_vbox :: 'a ⇒ 'a vbox`，`un_vbox :: 'a vbox ⇒ 'a`。
    - 一层是 `un_vbox (id (mk_vbox t))`：`id` 的 parameter 夹在两个 head 为 `vbox` 的类型之间，下界里的 parameter 来自下一层，上界里的来自上一层。
    - (12a) `on_real (un_vbox (id (mk_vbox (… (un_vbox (id (mk_vbox n0))) …))))`，`n0 :: nat`：外层的 parameter 先创建。
    - (12b) `feed (un_vbox (id (mk_vbox n0))) (λz. feed (un_vbox (id (mk_vbox z))) (λz. … on_real z))`，`feed :: 'a ⇒ ('a ⇒ bool) ⇒ bool`：类型从外层流向内层，所以沿着链的方向先创建。
    - 第一轮（C1）给每个 `id` 的 parameter 赋 `vbox ?n`；每层由此得到的两条 constraint 把下一层与上一层的 parameter 接起来，其中第二条不与拓扑序一致。N 层共 N − 2（12a）或 N − 1（12b）条这样的新增（实测）。
    - 实测：论文的双向搜索在每条这样的新增上走 2 步（12a）或 4 步（12b），与 N 无关；只在两个位置之间搜的做法（Pearce 与 Kelly）在这里每条走 Θ(N) 步（12a 在 N = 300 时共 269094 步，前者 596 步）。
13. `1 + 1 + … + 1 + i ≤ r`（N 个数字，`i :: int`，`r :: real`，都已声明）：C3 的一轮，它的 N 个 region 共用一条链。
14. 只用于 T14 (a)：`rel G (id x1) ∧ … ∧ rel G (id xN) ∧ on_real n0`（stand-in；`rel :: 'a ibox ⇒ 'a ⇒ bool`，`xi :: real`、`n0 :: nat` 已声明，`G` 没写类型）：第一个不动点上同一个类的 N 次合并。
    - `'a ibox` 是专为这一族声明的 stand-in：没有 map function，也没有 coercion，所以 F5 对 `?G <: ?a ibox` 适用，各个 `?a` 被 F2 合并。
    - 每次合并把「`id` 的实例的 parameter 到被合并的 parameter」那条 constraint 重新放进拓扑序：共 N 条（实测；两轮）。
    - 在 `'a grp` 上不行：测试里有 coercion 指向 `grp`（`o2g`），F5 不适用，一次合并也不发生。
15. 只用于 T14 (a)：`on_real (f1 n1) ∧ … ∧ on_real (fN nN) ∧ on_real (a1 + … + aN + r)`（`fi` 没写类型，`ni :: nat`；最后一项是族 3 的和；context 里有到 `fun` 的 coercion）：N 个等待中的 operator obligation。
    - 族 3 的那个和要 N 轮 C1；这 N 轮里 2N 个 waiting part 一直带着标记，而每轮碰到的都是别的 part，所以它们不被重新扫。
    - 然后一轮 C2 给每个 `?fi` 取 head `fun`，F7 解决各个 obligation。
    - 没有那个和，普通类型推断就读得出这段文本，引擎不运行。

**怎样计时**：term 事先解析好；机器空闲；预热一次后取 5 个样本的中位数；每个样本重复调用直到至少过去 20 ms。一个比值两边的样本交替着取，让两边碰到同样的负载。

- **只记录的一项：引擎对普通类型推断**（原来的闸门 1，那时的上限是 4 倍）：引擎在文本 T 上的第一次运行，对普通类型推断在 T* 上的运行。T* 是引擎的输出把每个类型换成 `dummyT`（即 coercion 全部写明的同一段文本）。在每个有 T* 的族、每个 N 上量。
  - **实测（2026-12-02 13:14 到 13:23 UTC，评审之后、闭包按 context 缓存之后的快版本；`Coercion_Prototype_Gates.thy`，结果在 `timing_gates.txt`）：多数族超过 4 倍。**
    - 倍数不随 N 变的族（N = 10 到 1000）：族 1 是 3.5 到 4.0；族 2 是 6.3 到 9.5；族 7 是 4.6 到 6.5；族 9 是 6.8 到 8.2；族 12b 是 15.5 到 19.7（它有 5N 轮）。
      - 这是每条 constraint 上的常数倍，不是随 N 的增长（T14 (a) 的计数是线性的）。
      - profile（族 2、族 12b，缓存之前做的）：没有单个热点，时间分散在函数式表的查找与更新上；每条 constraint 约 10 到 40 微秒，普通类型推断每个应用约 5 微秒。
    - 其余的族（3、4、5、6、10、12a、13、14、15）在 N = 10 时是 2.3 到 9.8 倍，随 N 下降，N = 1000 时是 0.04 到 1.0：普通类型推断在 T* 上本身随 N 平方增长（族 3：N = 1000 时引擎 99 ms，普通类型推断 1586 ms）。
    - 缓存之前，N = 10 时各族是 8 到 27 倍：每次调用重算 coercion graph 的闭包（测试的 context 里有 110 多个 stand-in 的 head），族 1 是 1.85 ms；缓存之后是 0.18 ms，对普通类型推断的 0.05 ms。
    - 族 11 没有读法，不在其中。
- **闸门 2（整个检查对原版）**：带原型的整个检查对带原版的整个检查，在族 1、族 4、以及带 stand-in 的 view 的族 1 上（原版第一算法读得出的形状）。在每个 N ≥ 30 上，最多 2 倍。
  - **实测（同上）：通过。** 族 1 是 0.84 到 0.93 倍；带 view 的族 1 是 0.74 到 1.00 倍。
    - 族 4（list 字面量）上原版慢得多：N = 30 时 72 ms，N = 100 时 3.7 秒，N ≥ 300 时一次检查超过 10 秒（不再计时）；原型是 2 ms、11 ms、99 ms、1.5 秒。
    - 上面族 4 的数是去掉 `Cons` 规则之前量的；之后还没有重测。
      - 那时原型的时间随 N 平方增长而计数是线性的，原因是 `Cons` 规则把各元素类型的 parameter 一个接一个地合并，在 substitution 里连成一条长链（profile：88% 在表查找）。规则去掉之后这个原因不再有。
      - 普通类型推断有同样的长链（T* 上 N = 1000 时 1.3 秒）。
- **只记录、不设上限的一项：整个检查，文本 T 对 T\***（同一次测量；两边都带原型，T* 由普通类型推断读出，引擎不运行）。它量的是「把 coercion 留给引擎」比「把 coercion 写出来」在整个检查上多花多少。
  - T* 的检查随 N 线性增长的族：族 1 是 1.2 到 1.7 倍；族 2 是 1.5 到 2.9 倍；族 9 是 1.5 到 2.8 倍；族 12b 是 3.2 到 6.6 倍。
  - 其余的族在 N = 10 时是 1.4 到 3.9 倍，N = 1000 时是 0.1 到 1.0 倍（T* 的检查本身随 N 平方增长）。
  - 绝对值：N = 10 时 T 的整个检查是 0.4 到 3.2 ms（T* 是 0.2 到 1.6 ms）；N = 1000 时是 0.17 到 1.3 秒（T* 是 0.14 到 2.8 秒）。
- **闸门 1（按语料加权，census 之后判定）**：在典型语料上（AFP 里开着 coercion 的 theory），全部类型检查的总耗时，新引擎不超过「coercion 都已写明、只用普通类型推断」的 1.2 倍。命题的大小与需要 coercion 的比例都取语料里的实际频率；不需要 coercion 的命题计为 1 倍。
  - 语料里命题的大小（AFP 2026-10-26，221 万个双引号字符串，静态统计；脚本与直方图在 `afp_sizes/`，第 16 节）：一半不超过 5 个词，90% 不超过 17 个，99% 不超过 47 个，平均 8.6 个；2000 个词以上的只有 13 个，在 6 个文件里。
    - 一个 w 个词的字符串最多容得下约 w/2 个 coercion，所以典型的命题在 N = 1 到 5 这一档；N = 1000 几乎不出现。
  - 这一档的实测（2026-12-02 15:55 UTC，N = 1、2、3、5、10；15 个有读法的族的最小、中位、最大；数据 `afp_sizes/small_n2.txt`，theory `Small_N.thy`）：
    - 只算推断：N = 1 时引擎 44 到 150 微秒（中位 88），普通类型推断 8 到 16 微秒（中位 12），倍数 5.0、6.8、9.9；N = 3 时倍数 3.6、7.0、16.7；N = 10 时 2.6、6.4、18.2。
    - 整个检查：N = 1 时 T 是 54 到 334 微秒（中位 138），T* 是 26 到 116 微秒（中位 49），倍数 2.1、2.7、3.9；N = 3 时倍数 1.6、2.6、5.7；N = 10 时 1.4、2.6、6.1。
    - 所以倍数在小尺寸上与大尺寸上差不多；一个只需要一处 coercion 的命题，整个检查多花约 0.1 毫秒。
  - 针对这一档的改动（第 2 节第 18 条）之后的实测（2026-12-02 19:05 到 19:11 UTC；只算推断，即引擎对普通类型推断在 T* 上；数据 `small_sizes/compare.txt`，theory `Meas2.thy`）。
    - 量法：同一个 prover 里同时载入三份原型，逐项对照：改动之前的（提交 `60a92d8`，快版本）、第一版改动的（`257a4d4`）、量的时候的（`"auto"`，界限 256 条与 10 × 条数 + 256）。每项取 40 段各约 20 毫秒里最短的一段。机器当时不空闲，同一行里各项可比，绝对值偏高。
    - 13 到 14 个族的中位倍数，改动之前 → 现在：N = 1 时 8.4 → 2.8，N = 2 时 8.8 → 2.9，N = 3 时 8.0 → 3.7，N = 5 时 7.9 → 4.3，N = 10 时 6.2 → 3.2，N = 20 时 5.3 → 4.9。
      - 族 7a、7b 不在这次对照里：这两族按名字找类型，三份原型同在一个 context 里时找错。另一次单独的计时里（`small_sizes/solvers_new_bounds.txt`），族 7b 在 N = 1 时是 29 微秒对普通类型推断 15 微秒，改路径缓存之前是 63 对 14。
    - 现在各族里最小与最大的倍数：N = 1 时 1.5（族 1）到 5.4（族 12b）；N = 3 时 1.6 到 19；N = 10 时 1.3 到 22（都是族 12b）。
    - 族 1（互不相干的合取项，没有 choice step）：N = 1 到 20 是 1.1 到 2.2 倍；N = 1 时引擎 10.0 微秒对 6.6 微秒。N = 1 时别的族：族 2 是 22 对 11，族 9 是 28 对 10，族 12b 是 61 对 11。
    - 倍数大的都是轮数随 N 增长的族（3、5、6、12、13、15）。它们在 N = 10 以上要先白扫到上限再交接：族 12b 在 N = 10 时是 22 倍，只用增量的求解器是 13 倍。
      - 所以 N = 20 时与改动之前相比，各族的中位数是 1.17 倍（变慢）：轮数少的族快了 2 到 3 倍，轮数多的族慢了 1.2 到 1.6 倍，而这组族里轮数多的占一半。
      - 可以再做的一步（没有做）：第一个不动点上 G 里最长的 parameter 链，是轮数的一个预告；链长而 constraint 又多时一开始就用增量的求解器。族 3、5、6、13、15 的链一开始就在；族 12 的链是第一轮才连成的，预告不了。
    - 其中「报错文字用到时才生成」一项：族 1 在 N = 1 时从约 50 微秒降到约 10 微秒（快版本）。
    - 分阶段计时（改之前 `small_sizes/phases_before.txt`）：N = 1 时求解占整个检查的三到六成，其中候选的条件 3、每一轮重建的图、试探各占一份；族 7b 的大头是每次检查重算 coercion 路径的第一步。
    - 整个检查上的倍数（13.4 上一段的量法）在这些改动之后还没有重量。
  - 判定所缺的数：语料里需要 coercion 的命题占比 p。这些命题上的倍数为 r 时，加权平均是 1 + p × (r − 1)。
    - 按整个检查的中位数 r = 2.7，p 不超过约 12% 时通过；按最差的族 r = 3.9，p 不超过约 7% 时通过。
    - p 由 census 量出（阶段 2，作者下令）；那时用语料里每个 batch 的实际大小和实际插入的 coercion 数来算，不用上面的中位数。
- 开销不随 N 增长这一点由 T14 (a)（操作计数）检验，不靠计时：计时在各次运行之间相差可达 1.73 倍，而且整个检查的时间会因为类型推断之外的原因增长（实测）。
- 原版第二算法的实测：N = 100 时 3 到 4 秒；族 2 在 N = 300 时约为第一算法的 200 多倍。

### 13.5 测试（`Coercion_Inference_Test.thy`）

用 ML 断言，把每个读法与一个关着 coercion 读的显式 term 比较（同一种模式下），所以测试是失败而不是打印。

- **T1** 第 9 节表的每一行，在 `false` 下；在 `true` 下等于原版记录的读法。
- **T2** `Coercion_Examples.thy` 的各行。
- **T3 顺序**：每段含合取、`=`、`if` 的文本以及每个 batch，在所有排列下读法相同（在该排列意义下）。
  - list 的元素的次序不在其内（第 2 节第 14 条）。list 的文本只记下各种写法、各种顺序的读法（`[r, i, y]` 与 `[y, r, i]`；`r # i # y # []`；按名字写的 `Cons`），不断言它们相同。
- **T4 batch**：每段文本单独读，等于它与一段不相干的、普通类型推断读不出的文本同批时的读法。
- **T5 保守性**：普通类型推断读得出的文本，与 `infer_types` 用 `op =` 比较相等；在一个仅测试用的选项下，检查在自己的输出上再跑并断言什么都不变（P10）。
- **T6 P6**：对每段测试文本，用 `fixes` 声明选出的类型再比较。包括（CM，`P_int :: int ⇒ bool`）：
  - `0 < sqrt (hd ns - 1) ∧ P_int (hd ns)`，读成 `sqrt (real (hd ns - 1))`，`ns :: int list`；
  - `0 < sqrt (the_elem A - 1) ∧ P_int (the_elem A)`，读成 `sqrt (real (the_elem A - 1))`，`A :: int set`；
  - 在带 `let ?x = "1"` 的证明里，`0 < sqrt (n - ?x) ∧ P_int n`，读成 `sqrt (real (n - 1))`，`n :: int`。
- **T7 写出来的类型**：带类型的 binder、`fixes`、写在 term 上的类型、步骤 2b 的各行、ML 构造的 `Free ("x", real)`、带类型的 `case` pattern、`((λH. b) :: T ⇒ _)`、嵌套的所写类型、一个变量上 N 个相同的所写类型。
  - P3 的两段文本（`map (λH :: 'a mon. units H = {}) Gs` 和 `∀H∈S. units (H :: 'a mon) = {}`），断言命题，也断言 type slot 是 `'a grp`。
  - 对带类型的 binder，文本按 `Syntax.check_terms` 的做法检查（term 连同 `Type_Infer_Context.prepare_positions` 为它各位置给出的 `TYPE` term），binder 位置的 `TYPE` term 必须是所写的定义域（`λH :: 'a grp. units H` 是 `'a grp`；`((λx. x + 1) :: nat ⇒ real)` 是 `nat`）。
- **T8 带类型参数的 head 与条件 3**：实例化参数的 view、丢参数的 view、operator 的各行、coercion 的类型变量上的 sort、不在源里的目标类型变量、两个 parent 的 merge、例 7（带与不带 `t2s`）、`on_s (Q x)`、`i = inverse 2`、例 10。另有这些文本：
  - `p = c ∧ p = m ∧ on_other p`（`m :: mid`，带 `t2s`）；带 `t2s` 的 `id y = c ∧ on_other y`；`y = m ∧ y = id t`（`t :: tiny`，另有类型 `m0` 和 coercion `m0 ⇒ mid`）；
  - `∀M∈Ms. M A = n`（`n :: nat`）；`M A = 0 ∧ M ∈ Ms` 与 `map (λM. (M A, M)) Ms` 的变体（`… = Ps`）。
  - 有到 `fun` 的 coercion 时（`P_real :: real ⇒ bool`，`n0 :: nat`；声明在原型的 `Coercion_Prototype_R5_Waiting.thy` 里；读法都是参考版本实测的）：
    - `f x ∧ P_real x ∧ x = n0` 读成 `f x ∧ P_real (real x) ∧ x = n0`，`x :: nat`；
    - `f n + k = r`（`n k :: nat`，`r :: real`）读成 `real (f n + k) = r`，`f :: nat ⇒ nat`；
    - `h y + n = r` 读成 `real (h y + n) = r`，`h :: 'a ⇒ nat`；
    - `f x ∧ gnb f ∧ P_real n0`（`gnb :: (nat ⇒ bool) ⇒ bool`）读成 `f x ∧ gnb f ∧ P_real (real n0)`，`x :: nat`；
    - `undefined x y = k ∧ P_real n0`（`x y k :: nat`）：4 轮（计数）。
  - 合并使环闭合、合并上方的计数器的三段文本（常量与 coercion 的声明在原型的 `Coercion_Prototype_R5_Merge_Cycle.thy` 里；`n0 :: nat`；读法都是参考版本实测的）：
    - `sqrt (fx (λu. g2 (fcx u) (unbx (id (cbx u)))))` 读成 `fcx (complex_of_real u)`，`u :: real`；
    - `on_big (qqg (id G) (appw on_mid (selg G)))` 读成 `on_big (m2b …)`，`G :: mid grp`；
    - `on_r (id (unbx (id (mkbx2 (id n0) (λv. on_r (id v))))))` 读成 `v :: nat`，`real` 在 `id v` 外面。
- **T9 报错的第一行** E0 到 E7。包括：`f x ∧ g y ∧ x = y`；`x = q ∧ x = r`；`fc x ∧ fe y ∧ x = (y :: _::cls)`；`real` 与 `rat` 的歧义（`z < 1 ∧ f z`）；「只选中一个 parameter、它唯一的候选不 fit」报 E2 而不是 E4；第 12 节「改报成 E4」的两个方向各一段文本。
  - 一轮里有两个选中的 parameter 失败（参考版本实测）：`z < 1 ∧ fcz z ∧ fpa x ∧ fpb x` 与它的另一种顺序（`fpa :: pa ⇒ bool`，`fpb :: pb ⇒ bool`，coercion `qa ⇒ pa`、`qb ⇒ pb`，`fcz :: complex ⇒ bool`，CM）：两种顺序都是 E3。
  - 没有读法、定义里的 head set 会变大的两段文本（参考版本实测）：`on_other (id (if b then w else c))`（7.6 head set 的例）与 `on_other (id (pick H w)) ∧ H = Gb`（`pick :: 'a grp ⇒ 'a ⇒ 'a`，`Gb :: big grp`，同样的类型）：都是 E2。
- **T10 插入的形状**：β-normal、η-short 的 coercion；bound 名保留，并且 type slot 是 coercion 的源类型；插入不产生 redex；用户自己的 redex 保留。
  - 关于 redex 的两条在 pattern 模式下、按 term 的结构来检查，因为 default 模式在 stage 0 做 β-规范化，打印也会收缩 redex。
- **T11 deferred node**，用 stand-in 的 kind（按参数的 head 决定的；带 `Refine` 与 `Choose` 的 `Var` kind，操作数与结果共用 `?t ⇒ ?t ⇒ ?t`；按第一个参数的 term 决定的；带 learning run 的）。包括 R1 的审计。文本：
  - 已声明 object 上的字段，以及链 `p.f.g`（各一次求解，计数）；`(λt. t.xpos) (mk k) + r` 与 `… < sqrt 2`，开着 coercion，恰好一次 learning run（计数）；`(λt. t.ih) ns` 被拒绝；`x.mem r` 读成 `mem (map real x) r`；类型为 `?a` 的 `Var` node 由 forced step 决定；`P x.f ∧ x = y.g ∧ is_mon x`；
  - `x * y`（`x :: nat`，`y :: real`）定成 `times`；一个交换参数的候选；
  - `filter (λH. H.parent ≠ H) Hs`（两次求解，计数）；`map (λp. p.x) ps`（一次）；上面变异清单里的两段 `filter` 文本，各一次求解读出；
  - `x * y = x + y` 的两种顺序，在「每轮一个」和「一次全部」两种策略下；`(λt. t.val) (mk k) * y`；两个互不相干的 D14 形 node 只做一次 learning run；
  - 两个 kind 在同一个 batch 里，default 模式：没有「Unbound schematic variable」，`Var` kind 的 `examine` 在 learning run 里一次都不被调用（计数）；
  - 一个没定下来的 node（`report`）；副本求解失败的 batch 报求解的错误，而不是 kind 的 `report`；一次 last check 的拒绝；只应用了 `Choose` 的一轮之后冲突，由 kind 的 `report` 报；开着与关着 coercion，每段不需要 coercion 的 node 文本读成相同的 term（`op =`）；原版推断下遇到 node；不活动的 kind 不引起任何查找。
  - 第 7 轮评审加的：
    - 已决定的 node 的参数是一个 abstraction，它要经 `fun` 的 map function 转换（`dot_mem fs (λn::nat. n)`：bound 变量的名字保留，没有 redex）；
    - 在不许插 coercion 的位置上的 node，它所选的应用需要一个 coercion（`bsel (dot_mem xs r)`：报错，与它的 E(C) 一样）；
    - object 内部需要 coercion 的字段访问（`prd (dot_f (if b then G else M))`）；
    - 三层嵌套的 node，一个决定的标记要越过一个已决定的 node（`tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r ∧ at_mon H w ∧ sqrt k0 = 0`，计数：1 次求解、0 个 final round）；
    - 11.3 的 walk 里再检查一次的 node（`(λt. dot_px t) p = n`，计数：0 个 final round）；
    - node 的类型已经满足的 `Refine`，kind 每次都答它，在时间限制下读出（`readings_t11_refine.txt`）；
    - 带 payload 参数的 stand-in kind（`on_real (pdot pl p)`，第 3 节第 8 条）；
    - 「不活动的 kind 不引起任何查找」另加一读：kind 活动而 batch 里没有 node 时，生成阶段也不查 head（`recognize` 的调用次数）。
  - 标了「计数」的文本要在别处带一个需要 coercion 的地方，否则尝试就读完了，求解器不运行（0 次求解）。原型里的文本与读法在 `Coercion_Prototype_T11.thy` 与 `readings_t11*.txt`。
- **T12 终止**：`f f`、`f (f, f)`、`x = [x]`（没声明）以 E6 告终；一个 `sets` 那样的 coercion 加循环约束以 E6 告终而不是死循环；`x = {x} ∧ g x` 的两种顺序（也进 T3）；在随机 coercion graph 上的小型随机测试。
- **T13 census**（阶段 2）。
- **T14 开销，确定性的**：
  - (a) 求解器数它的基本操作（constraint 的步数、计数器与性质的更新、head 的查找、region 遍历访问的 parameter 数、试探的步数、环检查的步数、等待扫描的步数、应用日志时碰到的 constraint 与 obligation 数、合并造成的进入拓扑序的次数、F7 试过的 obligation 数、按 substitution 读过的类型节点数）；对 13.4 的每个族，N = 1000 时每条 subtype constraint 的计数不超过 N = 100 时的 1.2 倍。
    - 有的族还要断言某项计数达到一个数，以保证它确实做了设它来做的工作：族 12「不与拓扑序一致的新增」至少 N − 2 次；族 14「合并造成的进入拓扑序」至少 N 次；族 15「等待扫描的步数」至少 N 步。
  - (b) 在一个仅测试用的选项下（名字见第 3 节第 1 条），求解器同时运行参考版本的代码（它被带进 `coercion_inference.ML`）。
    - 在它到达的每个不动点（fit trial、步骤 2b 的试探、final round 的副本里的也算），把 forced step 完整地过一遍、再跑一次 Tarjan 算法，都找不到可做的事。
    - 在每次选择之前的不动点，对 G 扫一遍算出的 waiting part、标志、计数器、以及正在处理的那一步的 ready set，与维护的相同；剩余的每条两个 parameter 之间的 constraint 都与维护的拓扑序一致。
      - 维护的 head set 包含于扫出来的；在以读法告终的一次运行里，只要某个不动点上两者不同，测试就失败。
      - 这一遍按 constraint 计数，平行的 constraint 各算一条（G 的每条边是一条 constraint）。
      - 含 node 的 batch 上还比对两项：维护的「parameter 出现在哪些未决 node 的类型里」的索引，与从未决的 node 现算的相同；这个不动点拿来检查的 node，与按 11.4 的条件把全部 node 扫一遍得到的相同。
      - 这一轮选中的每个 parameter 的 sort 与候选（按条件 1 到 3），与按定义扫一遍算出的相同。此前若已发现某个维护的 head set 比扫出来的小（上面一条），候选可以少。
      - 维护的有序表从头走一遍：标号严格递增，每个有标号的 parameter 恰好走到一次，每个元素记下的前一个元素就是刚走过的那个。
      - 对照用的「扫一遍」就是参考版本算每一轮所用的那个函数，不另写一份；它在检查里做的工作不进 (a) 的计数。
  - (c) 同一个选项设成「每一轮（等待、选择、候选、条件 3、fit trial）都由参考版本来算，不用维护的数据」时，两种模式用同一份 forced step 的代码；T1 到 T12 的每段文本和 T12 的每段随机文本，读成相同的 term（`aconv`，类型相同），或以相同类别的错误告终。
    - (b) 发现某个 head set 比扫出来的小的文本，两种模式都以报错告终即可。
  - (d) 小的 batch 先按扫描的方式求解、读过的量超过上限就交给增量的求解器（第 2 节第 18 条）：在哪里交接都不改变读法。
    - 测试用两种办法定交接的位置，「小」的界限都设成无穷大，使每个 batch 都先扫描。
      - 按读数：上限设成固定的读数 k，读过 k 之后交接；k 取 0、6、12、24、48、96、192、384。交接可以落在一轮的中间，被丢掉重做的工作由此测到。
      - 按不动点：一个仅测试用的 configuration option（原型里叫 `coercion_prototype_takeover`）让扫描在它的第 k 个不动点处交接，不管读了多少；k 取 0 到 5。不超过六个不动点的文本，每个不动点都交接过一次。
      - 只按读数不够（2026-12-03 实测）：扫描的开销一变，各个 k 落在哪个不动点之后就跟着变，「交接时不带此前各轮选中的 parameter」那个变异体曾因此漏网（下面）。
    - T1 到 T11 里带性质检查的每段文本，在每个交接位置下读成与 context 的求解器相同的 term，或以相同类别的错误告终。
    - T11 里标了「计数」的文本，在每个交接位置下的计数（求解次数、final round、轮数、fit trial 等）与参考版本的相同：交接时被丢掉重做的那一段工作只计一次。
    - 原型里另有两种设置把全部测试整个跑一遍：默认的界限；以及 k = 24 再加 (b) 的对照。
  - (a) 的算法：「每条 subtype constraint」指生成阶段产生的 constraint 的条数；每一种计数各自断言；N = 100 时是 0 的计数，N = 1000 时也必须是 0。
    - 除了 (a) 列出的操作，还数两项：「哪个 parameter 出现在哪些 constraint 里」的索引的更新次数；7.5 的 worklist 规则看过的 constraint 条数。
      - worklist 规则看过的 obligation 与 constraint 计在一起。为判断一个被碰到的 parameter 是不是 waiting root 而读的 obligation，计在等待扫描的步数里。
    - 这两项在族 11 上不受这个界限制：那是 P11 明说的例外（一轮冲突的各次单个试探经由一个没写类型的变量的 parameter 重复工作）。族 11 的其余计数照常断言。
- **每个测试都做变异检查**（在内存里把代码改错，测试必须失败）。下面每个变异都写明杀掉它的测试和文本；没有写明文本的还不算一项变异检查。
  - 其中能在参考版本上做的，已做成变异体在原型上跑过（现在 24 个），每个都被断言抓到（13.3）；汇总只记下每个测试文件里第一段不同的文本，所以写了两段文本的行，只确认了其中先出现的那一段。
    - 「只把这个身份传给一个 head 的新参数」一条还没有做成变异体。其余的属于快版本（T14）或阶段 0b（T11）。
  - 去掉 binder 规则：T7，`Main` 上的 `(λH. H) :: 'a grp ⇒ 'a mon`（读成 `λH. g2m H`；没有这条规则时是 E0）。
    - 在 `Complex_Main` 上杀不掉它（实测）：`fun` 有 map function，没有这条规则时 C1 给 binder 取「所写类型之上的最小类型」，正是所写的类型，读法相同。
  - binder 规则不管夹在中间的 constraint 的类型：T7 的 `TYPE` 检查。
  - 去掉步骤 2b：T7，例 5 和 `n < length xs ∧ (n::real) / 2 < 1`。
  - 步骤 2b 取 walk 里第一个所写类型：T3，`(y::int)^2 mod (p::nat) = 0 ⟹ even (p::int) ⟹ y < p` 的两种顺序。
  - 步骤 2b 取「head 加新参数」而不是整个所写类型：T7，`(xs :: real list) ≠ [] ∧ hd xs ≤ card A`（这个变异下读成 `xs :: nat list`）。
    - `(xs :: real list) ≠ [] ∧ g xs c` 杀不掉它（实测）：所写类型本身还是 coercion 的目标，把 `xs` 的元素类型压在 `real` 之下，C2 取到的仍是 `real`。
  - 变量的 parameter 只从 prepare 后的类型里取：T6，`hd ns` 一段。
  - 只把这个身份传给一个 head 的新参数：T6，`the_elem A` 一段。
  - 把 term binding 当变量：T6，`let ?x` 一段。
  - C2 与 C3 一起赋值：T6，例 3 和 `0 < sqrt (n div 2) ∧ P_int n`。
  - 选中的 parameter 逐个赋值：T3，`x = q ∧ x = r`（按文本次序时一种顺序 `x :: rat`，另一种 `x :: real`）。
  - 对不带类型参数的 head 跳过 fit trial：T8，例 10。
  - 去掉 fit 条件：T8，例 10 和 `M1 = M2`。
  - 条件 3 只看 sort、不看 head set：T8，`on_s (Q x)`、带 `t2s` 的例 7、`p = c ∧ p = m ∧ on_other p`。
  - 条件 3 不管空 sort 的 parameter：T8，带 `t2s` 的例 7、带 `t2s` 的 `id y = c ∧ on_other y`。
  - region 的遍历只到直接邻居：T8，带 `t2s` 的 `id y = c ∧ on_other y`（完整的 region 读成 `m2b (id y) = s2b c ∧ on_other (m2o y)`；只到直接邻居则是 E3）。
  - 上方的 parameter 被赋值时不更新 head set：T8 与 T14 (b)，`y = m ∧ y = id t`。
  - forced step 新增 constraint 时不更新 head set：T14 (b)，有到 `fun` 的 coercion 时的 `f f`（实测）。
  - 在第一个不动点就解决类型是 parameter 的 obligation：T8，例 6。
  - fit trial 把 E6 当成「不 fit」：T12，`f f` 必须是 E6。
  - 每轮都靠扫描重新算选中集合：T14 (a)，族 3（实测：N = 1000 时超过一分钟）、族 4。
  - forced step 新增 constraint 时不更新计数器：T14 (b)，`f f`（实测）。
  - 计数器数 parameter 的个数而不是 constraint 的条数：T14 (b)，`pr_real (x + x) ∧ pr_int x`（`x` 没写类型；两条平行的 constraint。实测；别的测试文本都杀不掉它）。
  - 应用日志时不碰被赋值的 parameter 所持有的 constraint，合并时改成取标志的「或」、并把新置的标志沿合并后 parameter 的全部 constraint 传播：T14 (b) 与 (c)，`on_r (id (unbx (id (mkbx2 (id n0) (λv. on_r (id v))))))`。
  - 合并时不让被赋值的 parameter 的 constraint 进入拓扑序：T14 (b) 与 (c)，`sqrt (fx (λu. g2 (fcx u) (unbx (id (cbx u)))))`（这个变异下是 E0，而不是 `u :: real`）。
  - 合并时赋值的是出现在较多 constraint 里的那个 parameter：T14 (a)，族 14（实测，N = 100 与 N = 1000：索引的更新 10703 与 1007003 次，worklist 规则看过的 10299 与 1002999 条，合并造成的进入拓扑序 4950 与 499500 次；constraint 条数是 602 与 6002）。
  - 快版本的 C1 只读第一个直接的带类型下界：T14 (b)，`(n::nat) = (i::int)`（实测：维护的候选是 `nat`、`int`、`real`、`complex`，扫出来的是后三个）。
    - 读法不变（仍是 `int n = i`），只是多做了 fit trial，所以记录读法的文件看不出它。
  - 快版本的条件 3 只走到直接邻居：T14 (b)，带 `t2s` 的 `id w = c ∧ on_other w`（实测：候选与扫出来的不同）。
  - 快版本把每个选中的 parameter 都当成 sort 为空：T14 (b)，`(x1::real) = 2 ∧ x1 ≤ card A`（实测）。
  - 从有序表里取出一个元素时不改它后一个元素记下的「前一个」：T14 (b)，`∀n::nat. sqrt n ≤ n - 1`（实测：从头走一遍走不回来）。
  - 每次应用日志都把所有带标记的 part 重新扫一遍：T14 (a)，族 15（实测：等待扫描的步数，N = 100 时 61200，N = 1000 时 6012000；constraint 条数是 802 与 8002）。
  - 「T14 (b) 对照的是参考版本自己的选择规则」的检验（不是一项变异，做过一次）：把那条共用的规则改成 C2 与 C3 一起选，快版本加 (b) 就在每段有 C2 的文本上报「C2 的 ready set 不同」（实测）。
  - 「检查做的工作不进计数」的检验（同上，做过一次）：让候选的对照用求解器自己的计数器，`undefined x0 y0 = k0 ∧ P_real n0` 的「条件 3 访问的 parameter 数」就从 1 变成 3（实测）。
  - 日志逐项应用、每条 constraint 按它入日志时的 substitution 读：T14 (b)，`f x ∧ gnb f ∧ P_real n0`（第 2 轮之前的不动点上，`?d` 必须有 lower 标志）。
  - 应用了一个 examination 的答案之后、或一个 final round 之后不应用日志：T14 (b)。examination 之后的：`on_real (dot_px p)`（实测：node 的索引与现算的不同）；final round 之后的：`(λt. ldot_xpos t) (mk k) + r`（实测：一个 waiting part 的标记与扫出来的不同）。
  - 单个的 fit trial 按创建次序停在第一个失败的 parameter：T9，`z < 1 ∧ fcz z ∧ fpa x ∧ fpb x`（这个顺序下这个变异报 E4）。
  - `?y` 被赋值后不把 `?q <: ?y` 放回 worklist：T14 (b)，例 1。
  - 对 fit trial 里新增的 constraint 跳过拓扑序检查：T14 (b)，`f f` 与上面合并使环闭合的那段文本（实测）；T14 (a)，族 12（这个变异下没有一条 constraint 不与拓扑序一致地进入，实测）。
  - 搜索的向前一步不报环：T14 (b)，`on_r (fxa (λu. u) (id n0)) ∧ on_r n0`（`fxa :: ('z ⇒ 'z) ⇒ 'z ⇒ 'z`；这个变异下不动点上留着一个环，实测）。
    - 只有两条 constraint 的环，闭合它的那条的下端另有一条更早的、来自别处的 constraint：向后的一步先走那一条，只有向前的一步碰到环。
  - 搜索的向后一步不报环：T14 (b)，`on_r (fx (λu. fx (λw. g2 (anyp w) (if c then w else u)))) ∧ on_r n0`（实测；是在 302 段枚举出的文本里找到的，其中 12 段杀得掉它）。
  - 同一步里向前和向后走到同一个还没访问过的 parameter 时不报环（论文 Figure 7 的字面）：T14 (b)，`on_r (fx (λu. id u)) ∧ on_r n0`（实测）。
  - 重排时不移动向后访问过的 parameter：T14 (b)，`feed (un_vbox (id (mk_vbox n0))) (λz. feed (un_vbox (id (mk_vbox z))) (λz. …))`，以及 `is_hom h ⟹ h (x * y) = h x * h y`（实测）。
  - 每一轮都靠扫描来读 part：T14 (a)，族 3（实测：扫描读过的 constraint 条数，N = 100 时 10200，N = 1000 时 1002000）、族 12。
  - 有序表里新的最低或最高元素取间隔的中点、不保持固定的间隔：T14 (a)，族 3（实测：标号写入 N = 100 时 267 次，N = 1000 时 8635 次，constraint 条数只多了 10 倍）、族 12。
  - 「搜索也沿着还在 worklist 上等着的 constraint 走」不是一项变异：读法和 T14 (b) 都看不出差别（实测），按分析它只多走几条边。
  - 路径的第一步被当成直接通到 constraint 右边的 head（第 6 节）：T8，两个 parent 的 merge（`a = c`）与 `on0 y`（实测）。
  - 试探更新维护的数据，或一个 parameter 被赋成带 head 的类型之后 7.5 的 worklist 重查它的全部 constraint：T14 (a)，族 11（实测；族 9 杀不掉这两个）。
  - 去掉 part 的等待：T8，`∀M∈Ms. M A = n`（有等待时读成 `em M A = real n`；没有时是 E4）。
  - F7 解决 obligation 之后不重算等待：T8，`∀M∈Ms. M A = n`。
  - 事件之后只重新扫 constraint 变了的 part：T8，`f n + k = r`（这个变异下是 E0）。
  - 不在任何 constraint 里的 waiting root 不算等待：T8，`undefined x y = k ∧ P_real n0`（这个变异下是 2 轮，不是 4 轮）。
  - C2 排在 C1 之前：T1，`∀H∈S. units H = {} ⟶ H = K`、`sqrt y = 2 ∧ y ≤ card A`。
  - 去掉第 12 节「改报成 E4」的规则：T9，那条规则两个方向的两段文本。
  - 一轮的选择互相冲突时，报错列出这一轮的全部取值，而不只是相冲突的那个 part 的：T4，`x = q ∧ x = r` 与一段不相干的 term 同批。
  - theory merge 之后不做闭包：T8，两个 parent 的 merge（`a = c`）。
  - `Refine` 之后不重算等待：T14 (b)，`?vone = Gn ∧ sqrt k0 = 0`（实测：这个变异去掉了 `Refine` 的赋值的日志项，计数器与扫出来的不同）。
  - 快版本里 node 的其余变异（都在快版本加 (b) 的设置下，实测）：
    - 类型里含被赋值 parameter 的 node 不再被拿来检查：`(λt. dot_ih t) ns`（「这个不动点检查的 node」与扫出来的不同）。
    - 被标记的 node 不再被拿来检查：`tsel0 (str (dot_px p) n) r = r`（同上）。
    - node 的索引不随赋值移动：`on_real (dot_px p)`（索引与现算的不同）。
    - 已决定的 node 留在索引里：`(λt. ldot_xpos t) (mk k) + r`。
    - 维护的 waiting part 标记不把「只出现在未决 node 结果部分的 parameter」当 waiting root：`on_real (dot_px p)`（标记与扫出来的不同）。
    - 一个决定所生成的应用里的赋值没有被记下：`on_real (dot_px p)`（不动点上还有 forced step 可做）。
    - 类型里含「被日志碰到、但没有被赋值的 parameter」的 node 不再被拿来检查：`at_mon H w ∧ prd (dot_f H) ∧ sqrt k0 = 0`（`at_mon :: 'a grp ⇒ 'a mon ⇒ bool`，第一个参数禁止 coercion）。
      - `H` 的类型是 `?a grp`，`?a` 只在一条 constraint `?w <: ?a mon` 里，所以第一个不动点上这个 node 不检查。第一轮（C2）给 `w` 取 head `mon`，F2 把新参数并到 `?a` 上：这条 constraint 消失，`?a` 没有被赋值，node 这时才可以检查。
      - 这个变异下：快版本加 (b) 报「这个不动点检查的 node」不同；不加 (b) 时读法相同，但多解一个副本（两次求解、一个 final round，而不是一次、零个）。
  - 让 C1 在 waiting part 里选：T11，`filter (λH. p ∈ H.carrier ∧ p = q) Hs` 和 `filter (λH. K ∈ H.subs ∧ K = G) Hs`。
  - object 还有 parameter 在剩余的 subtype constraint 里时就检查 node：T11，`(λt. t.ih) ns`。
  - 把 final 答案应用到副本上：T11，`(λt. t.xpos) (mk k) + r`。
  - `Choose` 与 `Decide` 在同一轮应用：T11，`(λt. t.val) (mk k) * y`。
  - 每个 node 调用一次 `examine_final`：T11，两个互不相干的 D14 形 node 只做一次 learning run（计数）。
  - stage 0 逐个 unify final 答案之后再算下一个：T11，`x * y = x + y` 在「一次全部」策略下，关着与开着 coercion 比较。
  - 去掉标记：T11，外层 node 的 `T` 没有 parameter 之后内层 node 才被 forced step 决定的文本（不解副本，计数）。
  - `args` 不写出内部的决定、或带着插入的 coercion：T11；文本待定，它要用「按第一个参数的 term 决定」的 stand-in kind，第一个参数里含另一个 kind 的 node 和一个需要 coercion 的 operand。
  - 保留已决定的 node 自己的 insertion point：T11，`x * y`（`x :: nat`，`y :: real`）定成 `times`，恰好一个 coercion 在 `x` 上。
  - 把别的 kind 的 `Var` head 原样交给 learning run：T11，一个 D14 的 stand-in node 与一个未决的 `Var` stand-in node 在同一个 final round 里，default 模式。
  - 去掉备忘：T11，`(λt. t.xpos) (mk k) + r` 恰好做一次 learning run（计数）。
  - 去掉 last check：T11，一段被 last check 拒绝的文本。
  - 上面写 T11 的十二项在原型的参考版本上都做成了变异体（`mutants.py` 里名字以 `node_` 开头），每个都被 T11 的测试抓到（实测）。抓到各项的 stand-in 文本（stand-in 与真实记号的对应写在 `Coercion_Prototype_T11.thy` 里），依上面的次序：
    - `filter (λH. p0 ∈ dot_carrier H ∧ p0 = q0) Hs`（`p0 q0 :: nat`，`Hs :: real grp list`）；
    - `(λt. dot_ih t) ns`；
    - `(λt. ldot_xpos t) (mk k) + r`；
    - `vmul ((λt. ldot_val t) (mk k)) y1`；
    - `on_real ((λt. ldot_xpos t) (mk k) + r) ∧ on_real ((λt. ldot_xpos t) (mk j) + r2)`；
    - `vmul x1 y1 = vadd x1 y1`，「一次全部」策略，靠记录的读法抓到。「关着与开着 coercion 比较」抓不到这一项：开着时 7.1 的尝试就是同一个推断，两边一起变；
    - `tsel0 (str (dot_px p) n) r = r` 的计数（这个变异下是两次求解、一个 final round，而不是一次、零个）；
    - `tsel (str (dot_px p) n) r = r`。这一项只做了前一半（`args` 不写出内部的决定）；「带着插入的 coercion」在原型里没有可以犯这个错的地方（写 `args` 的函数拿不到 coercion），没有做成变异体；
    - `vmul n r`（这个变异下 `n` 上有两个 coercion；R1 的审计也抓到）；
    - `vmul ((λt. ldot_val t) (mk k)) y1` 的 learning run 计数；
    - `(λt. ldot_xpos t) (mk k) + r`（这个变异下是两次 learning run）；
    - `tsel (str2 (vmul a1 b1)) r = r ∧ sqrt k0 = 0`（这个变异下读成 `sop_d (str2 (gmul a1 b1)) r = r ∧ …`）。
  - 只出现在未决 node 结果部分的 parameter 不算 waiting root：T11，`(λt. ldot_xpos t) (mk k) + r`（实测）。
  - 每个不动点都重新检查每个可检查的 node，不管它的类型变没变：T11，`?vone = Gn ∧ sqrt k0 = 0` 的 examination 计数（实测）。
  - 所选的 term 按它自己的类型用，不取新实例：T11，`dot_mem xs r`（实测）。
  - 不活动的 kind 也被查：T11，各 kind 都关掉时 `recognize` 的调用次数（实测）。
  - 第 7 轮评审加的九项（每个单独做成副本跑过，都被所写的文本抓到）：
    - 一个决定的应用按「允许插 coercion」生成，不按 node 所在位置的许可：T11，`bsel (dot_mem xs r)`（这个变异下读成 `bsel (mem (map real xs) r)`）。
    - 标记停在已决定的 node 上，不越过去：T11 的计数，`tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r ∧ at_mon H w ∧ sqrt k0 = 0`（这个变异下是 2 次求解、1 个 final round）。
    - 去掉路径压缩：T14 (a)，族 8g（看过的 node 从线性变成平方）。
    - 11.3 的推断不去看「等的 parameter 被绑定了」的 node：T11 的计数，`(λt. dot_px t) p = n`（这个变异下多一个 final round）。
    - `Refine` 把 `T` 放在前面 unify（−100 处一项，stage 0 处一项）：T11，`readings_t11_refine.txt` 的两段文本在时间限制内读不出。
    - 已决定的 node 的参数在 marker 写成 coercion 之后才放回去：T11 的 R1 审计，`dot_mem fs (λn::nat. n)`。
    - node 的 operand 内部继承 head 的条目：T11，`prd (dot_f (if b then G else M))`（这个变异下是 E0）。
    - batch 里没有 node 时生成阶段也查 head：T11，`readings_t11_inactive.txt`（`recognize` 的调用是 200 次而不是 140 次）。
  - 针对「扫描的求解器把状态交给增量的求解器」（T14 (d)）的两项，和不做成变异体的一项：
    - 交接时不带「此前各轮选中的 parameter」：T14 (d)，`fc x8 ∧ fe y8 ∧ x8 = y8`（实测：这个变异下在某个不动点处交接时报 E2「no common supertype」而不是 E4；`x9 = a ∧ x9 = b` 也抓到它）。
      - 这个变异只在「交接落在选出那些界的一轮与发现冲突的一轮之间」时改变结果。
      - 小尺寸的改动（第 2 节第 18 条）之后它曾漏网：那时只按读数交接，对这段文本只有读数是 41 或 42 时才落在那个区间里，八个 k 都不在其中（重跑全部变异体时发现，2026-12-03）。加了按不动点交接之后被抓到。
    - 交接时操作计数不退回到最近的不动点：T11 的计数（实测：八段文本各在某个上限处多算，如 `filter (λH. dot_parent H ≠ H) Hg` 读过 48 之后交接时是 4 轮、5 次 fit trial，而不是 3 轮、3 次）。
    - 交接之后轮数从 0 重新编号：没有文本抓到（实测：全部测试通过），按下面的分析，不带 node 的 batch 上也不会有。
      - 轮数只有一处用：第 12 节「改报成 E4」的规则要求相冲突的各个界「由同一轮选出」。这个变异只在「它们由两轮选出、两轮又都是那条规则认的那一步」时改变结果（参考版本报 E2 或 E3，变异下两轮编号相同而报成 E4）。
      - 上界由两轮 C1 选出的情形不会冲突：后一轮选的时候，条件 3 已经看到前一轮给下方那个 parameter 留下的上界，只留下与它有公共子类型的候选。
      - 下界由两轮 C2 或 C3 选出的情形：前一轮之后，取下界的那个 parameter 已有带类型的下界；它没有被 C1 选走，只能是它所在的 part 在等待，而后一轮要选的那个 parameter 与它在同一个 part 里，也选不了。
      - 这个论证靠「两个 parameter 在同一条 constraint 里就在同一个 part」；一个 node 的决定可以在两轮之间新生成 constraint，带 node 的 batch 不在论证之内。
      - 所以交接照样带上轮数（它也是 trace 里的轮号），但这一项不做成变异体；「改报成 E4」规则里的「同一轮」本身也因此没有测试能区分。
  - `batch ()` 把调用方 kind 自己的 node 也换成 free 变量：T11，`(λt. ldot_xpos t) (mk k) + r`（实测）。

## 14. 方案有意不做的事

- **不改 parser 对带类型 binder 的编码**：它会改变每个 session（包括不用 coercion 的）；binder 规则在要紧的地方有同样的效果。
- **不在 walk 途中就地插入，新引擎里没有第一算法**：它的成功结果正是那些悄悄读错。
- **不对读法做回溯搜索**：指数级，而且结果是悄悄的选择。
- **不把 coercion 放到算术的叶子上**（Lean 的做法）：它使 `n - 1` 的读法依赖上下文，并且需要第二条放置规则。
- **不设显式的 coercion 记号**（Lean 的 `↑`）：写在 term 上的类型已经能不写函数名地放一个 coercion。
- **打印时不隐藏 coercion**：打印出的文本会被用户和工具抄回 theory，必须读回同一个 term。
- **不在插入的 coercion 处加 PIDE markup**：位置信息不传给检查。
- **不在 HOL 里新增 map function**（如给 `set` 的 `image`）：它会改变所有开着 coercion 处的数值读法；theory 自己仍可以声明。
- **每对 head 不允许多个 coercion；声明时不告警；声明时不检查 lattice**。
- **开关没有 attribute、没有按块的形式**：theory 头部的选项已经给出按 theory 的范围；开关在 TR5 反正要删。
- **不在 waiting part 里做 C1**：它会使只有一种读法的文本报错。
- **不把同一轮里冲突的最小值 unify 掉**（如把 `x = q ∧ x = r` 读成 `x :: complex`）：那是变相的打破平局，并且多写一句话会把变量的类型变宽。
- **不做惰性的环检测**：晚出现的环不及时收缩，会让本该冲突的 fit trial 通过，从而改变读法。
- **不维护 sort 要求的集合**：条件 3 按需从维护着的 head set 计算；维护的 head set 在每个还存在读法的不动点上等于定义里的（7.6），所以在有读法的文本上实现就等于规格。
- **不做预检**：它的作用只有两个，一是让错误报得早一点，二是在登记了「目标类型包含源类型」的 coercion（如 `pt :: point ⇒ point set`）时，把一段有读法的文本在一种顺序下拒绝掉（`x = {x} ∧ g x`）。终止只靠个数防护。
- **等待不用 union-find**：等待是精确的，在改变它的事件之后重算；一个不会分裂的 union-find 会使它变粗，还得配上重建和一段论证。
- **不让一遍 walk 同时带着普通的 substitution 和约束的 substitution**：共用的 `prepare` 已经省下它能省的；那样做还会使 P2 依赖一份手抄的普通类型推断的 walk。
- **不跨 fit trial 记录冲突的赋值**：后面的试探并不在前面试探的状态上继续，所以记下的冲突可能挡住一个本来 fit 的试探。
- **不设「没有任何 node kind 活动」的选项**：那样 learning run 会把 concept 的 `Var` head 交给 `expand_binds`，而它在 default 模式下拒绝它们；11.2 的 `batch` 把别的 kind 的 head 换成 free 变量来解决这件事。
- **node 里没有位置字段**：`args` 给 kind 它需要的 term；引擎按 walk order 传递 node。
- **不把「被直接用法违背的所写类型」当成转换**：那会把变量压到它所写的类型之下，正是本 feature 要消除的事。
- **不省掉 stage 0 标准检查的第二遍运行**：它与 coercion 无关，可以另作一项改动。

## 15. 已知的弱点

- 开销（P11）：原型的快版本数过操作（13.3），没有计时。
  - F6 的 O(m^{3/2}) 对有合并的序列只是估计（P11）；测过的会用到搜索的文本只有族 12 和几段带环的短文本。
- 带类型参数的 head 上的完备性（P7）是猜想。
- R1 是论证加审计，不是按构造成立。
- 改写的工作量要到 census 第一次运行之后才知道。
- 7.6「这些轮怎样计算」是快版本唯一的规格。原型的快版本照它写成，在全部测试上与参考版本逐个不动点对照相同（T14 (b)、(c)）；这些测试没有覆盖 deferred node（阶段 0b）。
- 第 9 节「新引擎」一列由参考版本实测；参考版本本身没有经过完整的评审。
- 有到 `fun` 的 coercion 时，没写类型的 `f f` 要走很多轮才碰到个数防护：实测 482 轮（上限 1932 个 parameter，平均每轮创建约 4 个）。
  - 参考版本每轮都重扫，这段文本要 4 到 6 秒（几次运行在 4.3 到 5.8 秒之间；计数与最近一次的时间在 `timing_guard.txt`）；`f (f, f)`、`x = [x]` 只要几毫秒到几十毫秒，因为它们在 forced step 里或头几轮就碰到上限。
  - 快版本每轮只做与变化成比例的工作；它在这段文本上的时间要测（T14 (a)）。

## 16. 证据与讨论记录在哪里

都在 MLML 仓库的 `ai-artifacts/coercion_feature_team_2026-11-30/` 下（不提交）：
- `BRIEF.md`：第一轮的任务书（背景、实测到的失败、两个使用方）。
- `round1/JUDGE.md`、`round2/JUDGE.md`、`round3/JUDGE.md`：三轮裁判的报告；第三轮的 Part A 是本文档的英文底本，带逐条的源码出处；Part B 是对每条评审意见的裁定。
- `round1/PROBE_RESULTS.md`、`round2/PROBE_RESULTS.md`、`round3/PROBE_RESULTS.md`：在原版 Isabelle2026 上的全部实测；探针 theory 在各轮的 `probes/` 下。
- `round3/CONCEPT_D_REVIEW.md`：concept D 对第 11 节接口的评审。
- `round4/`：对本文档的评审（任务书 `BRIEF.md`、三份评审、六份辩护、裁判的报告 `JUDGE.md`）。裁判报告的 Part E 列出原型要改的地方，Part F 是改完之后要跑的探针。
- `round5/`：第四轮裁判要求的小范围复审（7.6「这些轮怎样计算」与 P11、`Cons` 规则、第四轮的改动是否如实写进本文档）：任务书 `BRIEF.md`、三份评审、五份辩护、裁判的报告 `JUDGE.md`。
- `round6/`：原型快版本的代码评审（不是对本文档的评审）：任务书 `BRIEF.md`、三份评审、五份辩护、裁判的报告 `JUDGE.md`；F6 所依据的论文的全文在 `hkmst.txt`（Haeupler、Kavitha、Mathew、Sen、Tarjan，arXiv 1105.2397）。
- `round7/`：deferred node 的代码评审：任务书 `BRIEF.md`、三份评审、六份辩护、裁判的报告 `JUDGE.md`（Part C 留给作者的两条、Part D 代码、Part E 文字与测试、Part F 探针）；应用裁定的任务书 `BRIEF_apply.md` 与报告 `REPORT_apply.md`（逐条的做法、每个探针的结果、与裁定不符的几处）。
- `small_sizes/`：针对小尺寸的改动（第 2 节第 18 条）在拷贝上的第一版：对原型的改动 `small_sizes.diff`（相对提交 `7a48017` 的 `coercion_prototype.ML`）、测量用的 theory `Prof1.thy`、数据 `solvers.txt`（改动之后）与 `small_n_before.txt`（之前）。正式文件里的是提交 `257a4d4`。
  - 其后的剖析与对照：函数级剖析 `profile_before.txt` 与分阶段计时 `phases_before.txt`（theory `Prof2.thy`）；三种求解方式在 N = 1 到 40 上的耗时与读数 `solvers_new_bounds.txt`（theory `Meas.thy`），由它选界限的脚本 `budget.py`；新旧三份原型的同场对照 `compare.txt`（theory `Meas2.thy`，汇总脚本 `summary.py`）。文件名里带 `loaded_machine` 的是机器忙时量的，只作参考。
- `stage0b/`：阶段 0b（deferred node 的原型）：两步的任务书 `BRIEF.md`、`BRIEF_step2.md`；第一步的报告 `REPORT_step1.md`（第 3 节是它交回的 22 处缺口）；node 代码的变异检查结果 `mutants_nodes_report.txt`；启动 prover 后降它优先级的脚本 `nice_prover.sh`。
- `afp_sizes/`：AFP 里命题字符串大小的静态统计（第 3 节第 14 条）：脚本 `scan.py`、`hist.py`，直方图 `hist_afp.txt`（每行是「词数 个数」）。
- `lookup_design/`：「所选的 term 的条件怎样容下 concept 的记号」（第 3 节第 16 条）：任务书 `BRIEF.md`，三份独立的设计方案 `design_a8ebd.md`、`design_ad4fe.md`、`design_ae4f3.md`，会话的对比与给 concept D 的六个问题 `SYNTHESIS.md`，会话的设计稿 `DESIGN.md`（没有定的两条在它的 4.9）。
- `round8/`：设计稿 `lookup_design/DESIGN.md` 的评审（第 8 轮）：任务书 `BRIEF.md`，三份评审意见 `review_1.md` 到 `review_3.md`，五份辩护 `defense_1.md` 到 `defense_5.md`，裁定 `JUDGE.md`；会话实跑裁定 E.1 的 theory `probes/R8_Probes.thy` 与结果 `probes/r8_probes.txt`。
- `round9/`：设计稿第 6 节（放宽后的 R1 与它的论证）的再评（第 9 轮）：任务书 `BRIEF.md`，两份评审意见 `review_1.md`、`review_2.md`，三份辩护 `defense_1.md` 到 `defense_3.md`，裁定 `JUDGE.md`；会话实跑裁定 Part F 探针 1 到 9 的 theory `probes/R9_Probes.thy` 与结果 `probes/r9_probes.txt`。
- `round10/`：设计稿第 6 节照第 9 轮裁定改过之后的短评审（第 10 轮）：任务书 `BRIEF.md`，两份评审意见 `review_1.md`、`review_2.md`，三份辩护 `defense_1.md` 到 `defense_3.md`，裁定 `JUDGE.md`；会话实跑裁定 Part F 探针 2、4、7、9 的 theory `probes/R10_Probes.thy` 与结果 `probes/r10_probes.txt`，其余探针的任务书 `probes/BRIEF_remaining.md`。
- `round11/`：第 10 轮之后改过的文字的小评审（第 11 轮）：任务书 `BRIEF.md`，评审意见 `review_1.md`，辩护 `defense_1.md`，裁定 `JUDGE.md`；会话实跑裁定 Part E 探针 1 到 4 的 theory `probes/R11_Probes.thy` 与结果 `probes/r11_probes.txt`。第 10 轮其余探针的 theory `round10/probes/R10_Probes_B.thy` 与结果 `r10_probes_b.txt`（后台 agent 所跑）。
- `mutants_rerun/`：小尺寸的改动之后重跑全部变异体：任务书 `BRIEF.md`，每个变异体的结论 `report_final.txt`，过程记录 `progress.md`，查漏网的那一个在哪些读数处交接才改变结果的探针 `probe/`，补了测试之后对照组、那个变异体与五种设置的结论 `after_fix/report.txt`。
- 原型的实测读法：`contrib/coercion/prototype/readings_*.txt`。
- 计时的实测（13.4）：`contrib/coercion/prototype/timing_gates.txt`（不进仓库；由 `Coercion_Prototype_Gates.thy` 重新生成）。
- 更早的测量（concept D 做的）：`ai-artifacts/concept_D_view_insertion_probes/judge/RESULTS.md`。
