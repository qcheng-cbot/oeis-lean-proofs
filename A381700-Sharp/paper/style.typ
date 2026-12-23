#let ink = rgb("#162e40")
#let deep = rgb("#075e57")
#let slate = rgb("#435968")
#let rim = rgb("#bbd2ce")
#let faint = rgb("#edf6f3")
#let sand = rgb("#f7f1e6")
#let sans = "Noto Sans"
#let small(body) = text(font:sans,size:8.5pt,fill:slate,body)
#let tag(body) = text(font:sans,weight:"bold",size:8.5pt,fill:deep,tracking:.4pt,body)
#let urlref(url,body) = link(url, text(fill:deep,body))
#let panel(body) = block(width:100%,above:10pt,below:10pt,radius:3pt,inset:11pt,fill:faint,body)
#let note(body) = block(width:100%,above:8pt,below:8pt,inset:(left:10pt,top:3pt,bottom:3pt),stroke:(left:2pt+deep),body)
#let headtitle(title,sub) = block(above:3pt,below:16pt)[
  #set par(leading:4pt,justify:false)
  #text(size:23pt,weight:"bold",title)
  #block(above:6pt,below:0pt)[#text(font:sans,weight:"bold",size:10pt)[Cheng Qian]#h(10pt)#small(sub)]
]
#let sheet(title,body) = {
 set document(title:title,author:"Cheng Qian",description:"A computer-assisted proof for OEIS A381700 and A381946. Mathematical derivation, text and verification by OpenAI Codex.",date:none)
 set page(paper:"a4",margin:(x:53pt,top:55pt,bottom:53pt),
   header:[#tag[INTEGER SEQUENCES   /   A381700 · A381946] #h(1fr)#small[23 December 2026  ·  UTC]#v(4pt)#line(length:100%,stroke:.55pt+rim)],
   footer: context [#line(length:100%,stroke:.55pt+rim)#v(2pt)#small[The sharp bound for digit-covering multipliers]#h(1fr)#small[#counter(page).display()   /   #counter(page).final().first()]])
 set text(font:"Libertinus Serif",size:12.35pt,fill:ink,lang:"en",hyphenate:false)
 set par(leading:.66em,spacing:.82em,justify:true)
 show heading.where(level:1): it => block(above:13pt,below:7pt)[#text(size:15pt,weight:"bold",fill:deep,it.body)]
 show heading.where(level:2): it => block(above:12pt,below:8pt)[#text(size:12.2pt,weight:"bold",it.body)]
 show math.equation.where(block:true): set block(above:6pt,below:6pt)
 show raw: set text(size:9.4pt,fill:deep)
 set table(stroke:none,align:right,inset:(x:6pt,y:4pt))
 body
}
