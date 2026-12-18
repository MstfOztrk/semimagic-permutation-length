"""Render the two papers from their Markdown sources. Requires matplotlib and reportlab."""
from pathlib import Path
from functools import lru_cache
import re
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
import matplotlib as mpl
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties

base = Path(__file__).resolve().parent
mpl.rcParams['mathtext.fontset'] = 'stix'
parser = MathTextParser('path')
fonts = Path(mpl.get_data_path()) / 'fonts' / 'ttf'
for key, name in [('R','STIXGeneral'),('B','STIXGeneralBol'),('S','DejaVuSans'),('H','DejaVuSans-Bold')]:
    fm.registerFont(TTFont(key,str(fonts/(name+'.ttf'))))
ink,accent,muted,pale = map(HexColor,['#142638','#006862','#4B6074','#EAF5F4'])
W,H = A4
L = 60
width = W - 2*L

@lru_cache(None)
def math(s, size):
    return parser.parse(s, 72, prop=FontProperties(size=size))

def formula(x,y,s,size):
    v = math(s,size)
    for f,sz,ch,u,t in v.glyphs:
        name = 'F'+Path(f.fname).stem
        if name not in fm.getRegisteredFontNames():
            fm.registerFont(TTFont(name,f.fname))
        pdf.setFont(name,sz)
        pdf.drawString(float(x+u),float(y+t),chr(ch))
    for u,t,w,h in v.rects:
        pdf.rect(float(x+u),float(y+t),float(w),float(h),fill=1,stroke=0)

def linewords(s,font,size):
    bold = False
    href = None
    s = re.sub(r'\[([^\]]+)\]\((https://[^)]+)\)',r'«\2»\1¬',s)
    for tok in re.findall(r'«[^»]+»|¬|\*\*|\$[^$]+\$|\s+|[^\s$*«¬]+',s):
        if tok.startswith('«'):
            href = tok[1:-1]
        elif tok=='¬':
            href = None
        elif tok=='**':
            bold = not bold
        else:
            ff = 'B' if bold else font
            w = math(tok,size).width if tok.startswith('$') else fm.stringWidth(tok,ff,size)
            yield tok,ff,w,href

def paragraph(s,y,font,size,color,lead,show):
    lines,words,line = [],[],[]
    for item in linewords(s,font,size):
        if item[0].isspace():
            if words:
                line.append(words)
                words = []
        else:
            words.append(item)
    if words:
        line.append(words)
    gap = fm.stringWidth(' ',font,size)
    row = []
    used = 0
    for word in line:
        w = sum(t[2] for t in word)
        if w > width:
            raise ValueError(word)
        if used+w>width:
            lines.append(row)
            row,used = [],0
        row.append(word)
        used += w+gap
    if row:
        lines.append(row)
    for row in lines:
        y -= lead
        if show:
            x = L
            for word in row:
                for tok,ff,w,link in word:
                    pdf.setFillColor(accent if link else color)
                    if tok.startswith('$'):
                        formula(x,y,tok,size)
                    else:
                        pdf.setFont(ff,size)
                        pdf.drawString(x,y,tok)
                    if link:
                        pdf.linkURL(link,(x,y-2,x+w,y+size))
                    x += w
                x += gap
    return y

def layout(page,no,scale,show=False):
    y = H-62
    for s in page.strip().split('\n\n'):
        if s.startswith('#'):
            level = len(s.split()[0])
            sz = {1:23,2:17,3:12}[level]
            y = paragraph(s[level+1:],y,'H' if level!=1 else 'B',sz,ink if level<3 else accent,sz*1.2,show)-5
        elif s.startswith('$$'):
            expr = '$'+s.splitlines()[1]+'$'
            sz = 15
            v = math(expr,sz)
            while v.width>width-14:
                sz -= 0.5
                v = math(expr,sz)
            pad = 11*scale
            if show:
                pdf.setFillColor(pale)
                pdf.roundRect(L,y-v.height-2*pad,width,v.height+2*pad,3,stroke=0,fill=1)
                pdf.setFillColor(ink)
                formula((W-v.width)/2,y-pad-v.height+v.depth,expr,sz)
            y -= v.height+2*pad+3
        elif s.startswith('|'):
            for i,row in enumerate(s.splitlines()):
                if i==1:
                    continue
                cells = row.strip('|').split('|')
                y -= 20*scale
                if show:
                    pdf.setFillColor(ink if not i else pale if i%2==0 else HexColor('#F8FAFB'))
                    pdf.rect(L,y,width,20*scale,stroke=0,fill=1)
                    pdf.setFillColor(ink if i else HexColor('#FFFFFF'))
                    for j,cell in enumerate(cells):
                        v = cell.strip()
                        x = L+width*(j+.5)/len(cells)
                        if v.startswith('$'):
                            formula(x-math(v,12).width/2,y+6*scale,v,12)
                        else:
                            pdf.setFont('S',10)
                            pdf.drawCentredString(x,y+6*scale,v)
            y -= 4
        else:
            ref = s.startswith('[')
            by = s.startswith('Mustafa Öztürk')
            size = (10 if by else 11 if ref else 13)*scale
            y = paragraph(s,y,'S' if by else 'R',size,muted if by else ink,size*(1.31 if ref else 1.43),show)
            y -= (6 if ref else 9)*scale
    return y

def render(lang):
    global pdf
    md = base / ('semimagic-permutation-length-'+lang+'.md')
    src = md.read_text(encoding='utf-8')
    pages = src.split('\n---\n')
    pdf = Canvas(str(md.with_suffix('.pdf')),pagesize=A4,invariant=1)
    pdf.setAuthor('Mustafa Öztürk')
    pdf.setTitle(src.splitlines()[0][2:])
    for i,p in enumerate(pages,1):
        pdf.bookmarkPage(str(i))
        pdf.addOutlineEntry(p.strip().splitlines()[0].lstrip('# '),str(i))
        pdf.setFillColor(accent)
        pdf.setFont('H',8.6)
        pdf.drawString(L,H-41,'MODULAR SEMIMAGIC MATRICES' if lang=='en' else 'MODÜLER YARI SİHİRLİ MATRİSLER')
        pdf.setFont('S',8.5)
        pdf.drawRightString(W-L,H-41,'PREPRINT   /   18 DEC 2026' if lang=='en' else 'ÖN BASKI   /   18 ARA 2026')
        pdf.setStrokeColor(accent)
        pdf.setLineWidth(.7)
        pdf.line(L,H-50,W-L,H-50)
        pdf.setFillColor(muted)
        pdf.drawString(L,34,'Mustafa Öztürk')
        pdf.drawRightString(W-L,34,f'{lang.upper()}     /     {i}   –   {len(pages)}')
        scale = 1.055
        while layout(p,i,scale)<55 and scale>.7:
            scale = round(scale-.01,2)
        end = layout(p,i,scale,True)
        print(lang,i,scale,round(end))
        assert end>=55
        pdf.showPage()
    pdf.save()

if __name__=='__main__':
    for lang in ['en','tr']:
        render(lang)
