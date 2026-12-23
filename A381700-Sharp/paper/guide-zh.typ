#import "style.typ": ink, deep, slate, rim, faint, sand
#import "numbers.typ": deepest
#set document(title:"2332 为什么恰好够用？",author:"Cheng Qian",description:"OEIS A381700 与 A381946 中文说明，OpenAI Codex 推导与撰写。",date:none)
#let cn="Noto Sans CJK SC"
#let num="Noto Sans Mono CJK SC"
#let txt(body)=text(font:cn,size:9.4pt,fill:slate,body)
#let head(body)=block(above:15pt,below:9pt)[#text(size:15.3pt,weight:"bold",fill:deep,body)]
#let boxx(body,col:faint)=block(width:100%,fill:col,radius:4pt,inset:(x:13pt,y:10pt),above:8pt,below:8pt,body)
#let digits(body)=text(font:num,size:12pt,weight:"bold",fill:deep,body)
#let strip(label,body)=grid(columns:(4.2em,1fr),align:(left+horizon,left+horizon),txt(label),digits(body))
#let t(body)=text(size:22.5pt,weight:"bold",fill:ink,body)
#set page(paper:"a4",margin:(x:48pt,top:55pt,bottom:54pt),
  header:[#txt[数列笔记   /   OEIS A381700 · A381946]#h(1fr)#txt[2026 年 12 月 23 日 · UTC]#v(4pt)#line(length:100%,stroke:.6pt+rim)],
  footer:context [#line(length:100%,stroke:.6pt+rim)#v(2pt)#txt[Cheng Qian   /   OpenAI Codex 推导与撰写]#h(1fr)#txt[#counter(page).display()   /   #counter(page).final().first()]])
#set text(font:cn,lang:"zh",size:12.3pt,fill:ink)
#set par(leading:.78em,spacing:.96em,justify:true)
#t[2332 为什么恰好够用？]

给你一个正整数，找一个尽量小的正整数去乘它。原数里出现过的数字，乘积里都要能找到，顺序、次数不限。还有一条规则，乘数本身至少有一位是 2 到 9。

以 16 为例，乘 11 得到 176，确实有 1 和 6，可惜 11 本身只含 1。乘 26 得到 416，两条都满足。逐一检查更小的乘数，可以确定 26 最小。

#boxx[
  #text(size:13pt,weight:"bold",fill:deep)[无论原数有多长，试到 2332 一定够。]  许多数用不着试这么远。不过确实有些数，试完 2331 还差一步。这就是“最优上界”的意思。
]
#head[270 和 2332 在回答不同的问题]

原论文第 2 页第 3 节给出了一个具体例子。对 42,941,736,805 来说，原评论写了 5609。实际上，乘 270 就得到 11,594,268,937,350，十种数字都出现了，包括末尾的 0。所有比 270 小的正整数都不合格。5609 也能做到，但它并非最小。

2332 回答的是另一个问题。假如你不知道我会给你什么正整数，按从小到大的顺序逐个试，至少要试到几，才敢保证一定能找到合格的乘数？

#head[第一个必须用到 2332 的数]
#boxx[
  #strip([原数],[41639587  00041639587])
  #strip([乘 333],[13865982471  13865982471])
  #strip([乘 2332],[97103516884  97103516884])
  #v(4pt)#txt[空格分隔每一块。第一块开头的零省略，第二块里的零要保留。]
]
这个原数用到了 0、1、3、4、5、6、7、8、9，唯独没有 2。乘 333 的结果漏了 0。乘 2332 的结果九种都有。比 2332 小的 2331 个正整数中，15 个只含 0 和 1，其余 2316 个都至少漏了一种必要数字。Lean 逐一验证了没有更小的合格乘数。

#head[为什么能造出无穷多个？]
把 #digits[00041639587] 这 11 位重复两次、三次、四次或更多次，都得到一样的最小乘数。因为 41,639,587 乘 2332 只有 11 位，所有更小的乘数也不会让这一块的乘积溢出到左边一块。首块省去开头的零，其余各块都补足 11 位。两块已经包含这两种情况，继续重复不会增加新的数字种类。

#boxx(col:sand)[
  *试一试。* 在这个 19 位的难例后面加一个 0。原来乘 333 只缺 0，现在乘积自带末尾的 0，333 就够了。可以在随附的离线网页中查看每个候选乘数的得失。
]
#pagebreak()
#t[怎样查完无穷多个数？]

一次检查就能排除一整类数。先看竖式乘法为什么有这个本领。

#head[从个位开始，写下的数字不会被改掉]
#boxx[
  #grid(columns:(1fr,1.45fr),gutter:8pt,
    [#digits[26 × 6 = 156]],[写下 6，把 15 进到下一位。],
    [#digits[26 × 1 + 15 = 41]],[写下 1，剩下的进位是 4。],
    [#digits[26 × 16 = 416]],[原数到头了，就把 4 写在最前面。])
]
在 16 左边加上任意数字，乘 26 的积仍然以 16 结尾。我们就这样从右往左读原数，对每个合格的候选乘数，分别记录进位和已经写下的数字种类。

#head[捷径一　凑齐十种数字即可停下]
如果某个乘数已经让乘积的末尾集齐 0 到 9，接下来原数左边再写什么都没关系。这个乘数对所有这些延伸都有效。

#head[捷径二　从长数中删去一段]
#boxx(col:sand)[
  #grid(columns:(4em,1fr,1fr,1fr),align:center+horizon,gutter:6pt,
    txt[长数], [左段], [#text(fill:rgb("#8b391a"),weight:"bold")[中段]], [右段],
    txt[短数], [左段], [#text(fill:slate)[删去]], [右段])
]
假设有些数，试到 2332 都找不到合格的乘数。挑其中最小的一个。读完右段时记一笔，再读完中段记一笔。如果这两次原数所用的数字种类相同，且对每一个候选乘数，两次的进位也相同，那么删掉中段就能得到更短的数。

为什么能删？右段的乘积没有变。两次进位相同，所以处理同一个左段时，算出来的结果也一样。短数的乘积拥有的每种数字，在长数的乘积里都还在。又因为原数要求的数字种类相同，短数能用的乘数，长数也能用。这就和“最小的反例”矛盾了。

例如，读完 9999 或 99999 时，每个候选乘数的进位都等于它自身减 1。删去一个 9，把 199999 缩成 19999。乘 6 时，短数得到 119994，长数得到 1199994，短数乘积里的每种数字都保留了。

这里左段必须还有数字。程序先检查原数在当前位置结束的情况，然后才对继续往左延伸的数使用这条捷径。末尾是 0 的数可先去掉末尾的 0，乘完再补上。

#head[程序实际查到了哪里？]
直接验证 2332 的程序走过 65,675,318,759 个节点，最深读到第 #deepest 位时，已没有任何需要继续的分支。哪怕原数有一万位，也会落到已经排除或能缩短的情形里。程序设了 64 位的安全限制，真有分支到那里还没处理完，就会报错。

#txt[分类检查把上限降到 2331。删去中段还须保证短数与长数同时符合重复规律，或同时不符合。结果证实，恰好需要 2332 的数只有上一页那一族。Lean 的 900 组计算全部通过，使用 native_decide，依赖编译器及原生执行。]
