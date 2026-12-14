#let ink = rgb("#162f47")
#let teal = rgb("#00675f")
#let slate = rgb("#41566b")
#let sans = "Noto Sans"
#let small(content) = text(font:sans,size:8.3pt,fill:slate,content)
#let labeltext(content) = text(font:sans,weight:"bold",size:8.5pt,fill:teal,tracking:.65pt,content)
#let title(body) = block(above:4pt,below:13pt)[#set par(leading:6pt,justify:false)
#set text(hyphenate:false)
#text(size:22.5pt,weight:"bold",body)
#block(above:7pt,below:0pt)[#text(font:sans, size:10.2pt, weight:"bold")[Cheng Qian] #small[ ·  Responsible submitter] #h(1fr) #small[AI-generated research note  ·  Lean 4.24.0]]]
#let abstract(body) = block(width:100%,above:3pt,below:11pt)[#set par(leading:.5em)
#text(size:11.1pt)[*Abstract.* #body]]
#let result(body) = block(width:100%,above:10pt,below:11pt,inset:(x:12pt,y:9pt),radius:3pt,fill:rgb("#eaf5f1"),body)
#let ref(url,body) = link(url,text(fill:teal,body))
#let paper(short,body,full-title: none) = {
 set document(title: if full-title == none { short } else { full-title }, author:"Cheng Qian",
   description:"AI-generated mathematics and Lean proofs. Original results reviewed by Cheng Qian.")
 set page(paper:"us-letter",margin:58pt,
   header:[#labeltext[MATHEMATICAL NOTES] #h(1fr) #small[14 December 2026]],
   footer:context [#small(short) #h(1fr) #small[#counter(page).display()   /   #counter(page).final().first()]])
 set text(font:"Libertinus Serif",size:11.7pt,fill:ink,lang:"en")
 set par(leading:.48em,spacing:.66em,justify:true)
 show heading.where(level:1): it => block(above:13pt,below:6pt)[#text(size:14.2pt,weight:"bold",fill:teal,it.body)]
 show heading.where(level:2): it => block(above:10pt,below:4pt)[#text(size:12.3pt,weight:"bold",it.body)]
 show math.equation.where(block:true): set block(above:6pt,below:6pt)
 show raw: set text(size:9.1pt,fill:teal)
 body
}
