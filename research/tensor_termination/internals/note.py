"""Lay out the illustrated four-page note. Run from internals with ReportLab."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
import construct as c

base=Path(__file__).resolve().parent
out=base/'output'/'pdf'/'alternating.pdf'
out.parent.mkdir(exist_ok=True,parents=True)
doc=Canvas(str(out),pagesize=(612,792),pageCompression=1)
doc.setTitle("Complete alternating normal magic squares in every order from four onwards")
doc.setAuthor("Arithmetic dynamics research notes")
ink='#132F41'
body='#212D34'
muted='#50606A'
sea='#006D64'
light='#DFF1EC'
sand='#FFF0CF'
ochre='#875315'
def text(x,y,msg,size=10,font='Helvetica',color=ink,center=False):
    doc.setFont(font,size)
    doc.setFillColor(HexColor(color))
    if center: doc.drawCentredString(x,792-y,msg)
    else: doc.drawString(x,792-y,msg)
def rect(x,y,w,h,fill):
    doc.setFillColor(HexColor(fill))
    doc.rect(x,792-y-h,w,h,stroke=0,fill=1)
def para(y,msg,end,x=54,w=504,size=12,leading=16,font='Times-Roman',color=body):
    style=ParagraphStyle('p',fontName=font,fontSize=size,leading=leading,textColor=HexColor(color))
    p=Paragraph(msg,style)
    _,h=p.wrap(w,800)
    if y+h>end+.5: print("check spacing",y,y+h,end,msg[:52])
    p.drawOn(doc,x,792-y-h)
def head(i,label):
    rect(54,34,15,3,sea)
    text(54,55,'ARITHMETIC  DYNAMICS     /     RESEARCH  NOTE',8.8,'Helvetica-Bold',sea)
    text(485,55,'NOTE    06.'+str(i),9,'Helvetica-Bold',muted)
    rect(54,739,504,.7,'#C5D5D7')
    text(54,757,label,9,'Helvetica',muted)
    text(535,757,f'{i} / 4',9,'Helvetica-Bold',sea)
def title(y,msg,size=24):
    text(54,y,msg,size,'Times-Bold')
def section(y,msg):
    text(54,y,msg,14,'Helvetica-Bold',sea)
def grid(m,x,y,s,centers=(),ends=(),border=False):
    n=len(m)
    for i,row in enumerate(m):
        for j,val in enumerate(row):
            bg='#F1F4F4' if not border or i in (0,n-1) or j in (0,n-1) else '#E5E9E9'
            fg=ink
            if j in centers:bg,fg=light,sea
            if j in ends:bg,fg=sand,ochre
            if border and j in centers+ends and i in (0,n-1):
                bg,fg=(sea,'#FFFFFF') if j in centers else (ochre,'#FFFFFF')
            rect(x+j*s,y+i*s,s-1,s-1,bg)
            text(x+(j+.5)*s-.5,y+(i+.65)*s,str(val),min(12,s*.46),'Helvetica-Bold' if j in centers else 'Helvetica',fg,True)
def equation(y,msg):
    para(y,msg,y+32,70,476,13,17,'Times-Italic',ink)
head(1,'The existence theorem')
title(98,'Complete alternating magic squares',28)
title(129,'in every order from four onwards',28)
para(153,'Takemura found 16 completely alternating classes among the 880 fourth-order magic squares up to rotations and reflections. Section 12 of his preprint asks whether any exist at higher orders. A dependence among a few columns gives a construction that survives repeated enlargement.',210)
rect(54,220,504,59,light)
text(70,241,'THEOREM',9,'Helvetica-Bold',sea)
text(70,263,'A completely alternating normal magic square exists exactly when n is at least 4.',13.1,'Times-Bold')
section(311,'1    What has to cancel')
para(323,'A normal magic square of order <i>n</i> uses the integers 1 through <i>n</i><super>2</super> once each. Every row, column and long diagonal sums to <i>n</i>(<i>n</i><super>2</super> + 1)/2. Select one cell in each row and each column. Each resulting sum belongs to an even or an odd permutation. Complete alternation means that at every positive degree, the sum of the powers of the even selections equals that of the odd selections.',403)
para(410,'For <i>n</i> at least two, write <i>V</i><sub>j</sub>(<i>z</i>) for the column with entries <i>z</i><super>Mij</super>, using the corresponding entries of the square as exponents. The determinant of these columns is a polynomial whose coefficient at each exponent is the signed count of selections with that sum. Substituting <i>z</i> = exp(<i>t</i>) gives the signed moments as derivatives at zero, including a zero constant term. Hence complete alternation is equivalent to the determinant vanishing identically.',508)
section(536,'2    A column relation that can be extended')
para(548,'Choose disjoint sets of columns C and E, with twice as many columns in E as in C. In each row every center <i>x</i> in C must supply exactly two endpoints <i>x</i> minus one and <i>x</i> plus one in E. Only the multiset matters. The endpoints may be distributed differently in every row.',606)
rect(54,616,504,35,light)
equation(625,'Sum of the columns V<sub>j</sub> in E = (z + z<super>-1</super>) times the sum of the columns V<sub>j</sub> in C.')
para(663,'For a nonempty choice of centers this proves singularity over the rational function field. Shifting every entry by the same amount preserves the relation. So does replacing every entry <i>x</i> in a row by <i>P</i> minus <i>x</i>. These are the two operations used in the border construction.',727)
doc.showPage()
head(2,'Four, five and seven are handled directly')
title(94,'Three small orders')
section(124,'3    An order-four square')
a=c.SEEDS[4]
grid(a,54,143,32)
para(143,'Each row of the transpose has the form (<i>x</i>, <i>y</i>, 17 minus <i>y</i>, 17 minus <i>x</i>). Divide its exponential row by <i>z</i><super>x</super> to obtain (1, <i>U</i>, <i>V</i>, <i>UV</i>), where <i>U</i> has exponent <i>y</i> minus <i>x</i> and <i>V</i> has exponent 17 minus <i>y</i> minus <i>x</i>, both with base <i>z</i>. The first two rows have <i>U</i> = <i>z</i><super>8</super>. The other two have <i>V</i> = <i>z</i><super>-1</super>. The coefficients of (<i>U</i> - <i>z</i><super>8</super>)(<i>V</i> - <i>z</i><super>-1</super>) in this basis give a nonzero vector annihilated by the four rows.',277,204,354)
section(305,'4    Orders five and seven')
para(319,'In each row the two green entries are the two gold entries after shifting one by minus two and the other by plus two. Their order is allowed to change. With column indices starting at one, write the green columns as <i>a,b</i> and the gold columns as <i>c,d</i> in the order specified below.',373)
grid(c.SEEDS[5],75,393,33,(0,4),(1,3))
grid(c.SEEDS[7],309,393,29,(1,3),(0,5))
text(75,579,'Order 5',11,'Helvetica-Bold',sea)
text(75,596,'(a, b, c, d) = (1, 5, 2, 4)',10,'Helvetica')
text(309,616,'Order 7',11,'Helvetica-Bold',sea)
text(309,633,'(a, b, c, d) = (2, 4, 1, 6)',10,'Helvetica')
equation(649,'V<sub>a</sub> + V<sub>b</sub> = z<super>-2</super> V<sub>c</sub> + z<super>2</super> V<sub>d</sub>')
para(681,'The relation proves complete alternation in both cases. The entries and the line sums 34, 65 and 175 of these three squares can be checked directly.',723)
doc.showPage()

head(3,'Starting the two inductions')
title(94,'Two starting squares and the border')
section(124,'5    The even and odd constructions')
para(138,'The center columns are green, their endpoints gold. Order six uses one center and order nine uses two. A single center would require equal counts of each sign in either endpoint column to balance the column sums. That is impossible for odd order.',192)
grid(c.SEEDS[6],69,206,30,(5,),(1,3))
grid(c.SEEDS[9],303,206,26,(4,0),(3,6,7,1))
text(69,405,'Order 6',11,'Helvetica-Bold',sea)
text(69,422,'C = (6)      E = (2, 4)',10,'Helvetica')
text(303,460,'Order 9',11,'Helvetica-Bold',sea)
text(303,477,'C = (5, 1)      E = (2, 4, 7, 8)',10,'Helvetica')
section(515,'6    Enlarging a square by two')
para(528,'Let <i>N</i> be the new order, <i>P</i> = <i>N</i><super>2</super> + 1 and <i>L</i> = 2<i>N</i> - 2. Add <i>L</i> to the old square and put it at the center. The unused numbers are the pairs (<i>i</i>, <i>P</i> - <i>i</i>) for indices 1 through <i>L</i>. Label the high entry +<i>i</i> and the low one -<i>i</i>. The doubled deviations from the mean are then ±(<i>P</i> - 2<i>i</i>).',587)
para(590,'Starting at the upper left, put the labels +<i>x</i>, +<i>y</i>, -<i>x</i>, -<i>y</i> clockwise in the corners. Put +A and -B along the top interior, +C and -D on the left interior. The labels here partition 1 through <i>L</i> by absolute value. Complete the bottom and right interiors with opposite signs in the same columns and rows. Each inner line and both long diagonals gain exactly <i>P</i>. It remains to balance just the top and left.',670)
para(676,'For each center reserve three consecutive top labels of one sign. Put the middle value above the center and the ends above two unused endpoint columns. The bottom gives the same relation by complementation. Fill other positions in either interior freely from its assigned labels.',729)
doc.showPage()
head(4,'Completing the existence proof')
title(94,'Balancing the border')
section(123,'7    Even target order N = 2m + 2, with m at least 3')
para(138,'Use the first template for even <i>m</i> and the second for odd <i>m</i>. The sets A, B, C, D here designate border indices. The letter <i>b</i> indexes the two templates.',178)
for i,row in enumerate([['b','x','y','A','B','C','D'],['2','1','2','9','3, 4, 5','6, 10','7, 8'],['3','1','2','4, 14','3, 5, 6, 7','8, 11, 13','9, 10, 12']]):
    rect(54,182+22*i,504,21,ink if i==0 else light)
    for xx,item in zip([73,111,149,205,298,405,505],row):
        text(xx,196+22*i,item,10,'Helvetica-Bold' if i==0 else 'Helvetica','#FFFFFF' if i==0 else ink,True)
para(259,'Including corners, each side has the same number of positive and negative labels and their index sums agree. Put <i>r</i> = (<i>m</i> - <i>b</i>)/2. Increase every magnitude by 4<i>r</i>, retaining its sign. Both equalities persist. Divide the remaining 4<i>r</i> pairs (<i>i</i>, <i>L</i> + 1 - <i>i</i>), for 1 through 4<i>r</i>, equally among the four sets. Identical pair sums preserve balance, each interior now has 2<i>m</i> entries, and the consecutive triple in B survives.',347)
section(369,'8    Odd target order N = 2m + 1, with m at least 5')
para(383,'Use <i>x</i> = 4<i>m</i> and <i>y</i> = 2. All integer ranges below include both ends.',405)
for i,(a,b) in enumerate([('A     3m + 1 through 4m - 1','B     1 and m + 1 through 2m - 1'),('C     2m + 1 through 3m','D     3 through m and 2m')]):
    rect(54,413+22*i,504,21,light)
    text(67,427+22*i,a,10.5,'Helvetica',ink)
    text(300,427+22*i,b,10.5,'Helvetica',ink)
para(470,'Each interior has 2<i>m</i> - 1 entries. Including corners, both top and left have one more positive label than negative. On each the positive index sum minus the negative index sum equals 2<i>m</i><super>2</super> + 2<i>m</i> + 1 = <i>P</i>/2 by direct summation. Thus the deviations sum to zero. Both A and B contain a triple. The two inductions and the three small examples now cover every order from four onwards.',541)
section(560,'9    Lower orders and verification')
para(574,'The first moment at order one is one. Order two would require repeated entries. At order three all eight oriented squares have second moment of absolute value 144. One can list them by choosing two disjoint ordered triples summing to 15, forcing the third row by the columns and testing both diagonals, range and distinctness. This completes the proof.',641)
para(650,'The accompanying program checks signed permutation histograms through order 13, the squares through order 101 and the border equations through order 500.',684,54,504,10,13,'Helvetica',muted)
para(692,'[1] K. Takemura, fourth-order classification, Section 12. <link href="https://arxiv.org/abs/2601.06131" color="#006D64">arXiv:2601.06131</link><br/>[2] For background on complementary borders see <link href="https://arxiv.org/abs/math/0305271" color="#006D64">arXiv:math/0305271</link>.',725,54,504,9.5,13,'Helvetica',muted)
doc.showPage()
doc.save()
