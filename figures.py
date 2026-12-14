"""Rebuild the two vector figures used in the papers and Chinese guide."""
from pathlib import Path
from math import sin, cos, pi
from check_A401663 import faces, formula


def write(name, width, height, parts):
    Path(name+".svg").write_text(
        f'<svg viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
        'xmlns="http://www.w3.org/2000/svg">\n' + "\n".join(parts) + "\n</svg>\n")


def circles():
    n = 6
    R = 125
    def pos(i):
        return R*cos(i), -R*sin(i)
    def coord(x,y):
        return f"{257+x:.7f},{257+y:.7f}"
    def vertex(edge):
        i,j = divmod(edge//2,n)
        x,y = pos(i)
        u,v = pos(j) if i != j else (-x,-y)
        return coord(x+u,y+v), j if i != j else i+pi
    paths = []
    colors = {2:"#f8b76b",3:"#92d7c4",4:"#b0ccf3"}
    def draw(cycle):
        if len(cycle) == n:
            return
        d = "M" + vertex(cycle[0])[0]
        for e,f in zip(cycle,cycle[1:]+cycle[:1]):
            finish,_ = vertex(f)
            a = vertex(e)[1]
            i = e//(2*n)
            b = next(j if j!=i else i+pi for j in range(n) if vertex(2*(i*n+j))[0] == finish)
            large = int(((b-a)*(1-2*(e%2)))%(2*pi) > pi)
            d += f" A{R},{R} 0 {large} {e%2} {finish}"
        paths.append(f'<path d="{d} Z" fill="{colors[len(cycle)]}" stroke="#183d55" '
                     'stroke-linejoin="round" stroke-width="2.3"/>')
    assert faces(n,draw) == (5,8,8)
    assert len(paths) == 21
    paths.append('<circle cx="257" cy="257" r="5" fill="#173349"/>')
    write("six",514,514,paths)
    zoom = [v.replace('stroke-width="2.3"', 'stroke-width=".13"') for v in paths[:-1]]
    zoom.append('<circle cx="257" cy="257" r=".42" fill="#173349"/>')
    write("zoom",42,42,['<g transform="translate(-236,-236)">',*zoom,'</g>'])


def chart():
    X = lambda n: 54 + 1.08*n
    Y = lambda d: 235 - 0.54*d
    s = []
    def label(x,y,title,color="#345069",anchor="middle"):
        s.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}" '
                 f'font-size="17" font-family="Noto Sans">{title}</text>')
    for d in (0,100,200,300):
        s.append(f'<path d="M54 {Y(d)} H835" stroke="#d3dee4" stroke-width="1.2"/>')
        label(39,Y(d)+5,d,anchor="end")
    for n in (2,100,200,333,500,600,688):
        label(X(n),260,n)
    for n in (333,688):
        s.append(f'<path d="M{X(n)} {Y(333)} V235" stroke="#b87554" stroke-dasharray="5,4"/>')
    for lo,hi,c in ((2,333,"#007568"),(333,688,"#b0491f"),(688,720,"#007568")):
        points = " ".join(f"{X(n):.2f},{Y(formula(n)[0]):.2f}" for n in range(lo,hi+1))
        s.append(f'<polyline points="{points}" fill="none" stroke="{c}" '
                 'stroke-linejoin="round" stroke-linecap="round" stroke-width="3.5"/>')
    for n in (333,688):
        s.append(f'<circle cx="{X(n)}" cy="{Y(333)}" r="5" fill="#b0491f"/>')
    label(X(510),Y(333)-14,"D = 333","#af421b")
    label(29,28,"D")
    label(845,260,"n")
    write("runs",868,273,s)


if __name__ == "__main__":
    circles()
    chart()
