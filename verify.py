"""Exact replay. The indices are the result numbers in the manuscript."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
import re

rng = Random(20261218)
counts = Counter()
Z, O, H = F(0), F(1), F(1, 2)


def check(i, ok):
    if not ok:
        raise AssertionError((i, counts[i] + 1))
    counts[i] += 1


def draw():
    return F(rng.randint(1, 30), rng.randint(1, 13))


def clip(lo, hi, x):
    return max(lo, min(hi, x))


def reward(v, z):
    return 2*v*z-z*z


def pi(d, s, f, p):
    return 2*d*f+2*(s-d)*min(f, p)-f*f


def best(d, s, f, p, w):
    # Endpoints, both unconstrained vertices, the kink, and a random deviation.
    return f >= Z and all(pi(d,s,f,p) >= pi(d,s,z,p) for z in (Z,d,s,p,w))


def ne(d,s,u,f,p,w):
    return best(d,s,f,p,w) and best(d,u,p,f,w)


def run(j):
    r = draw()
    m = r+draw()
    q = m+r+draw()
    lo, hi = m-r, m+r
    v, a = q*q-m*m+r*r, 2*(q-m)
    eps = min(lo,r,q-hi,O)/997
    f, p, w = draw(), draw(), draw()
    x, z = min(f,p), f+eps
    check(1, 2*x == f+p-abs(f-p))
    check(2, (x < min(z,p)) == (f < p))
    check(3, min(x,z) == min(z,x) == x < min(z,z))
    for i,h in ((f,p),(x,x)):
        cost = i*i+h*h
        check(4, 2*x*x <= cost)
        check(5, (cost == 2*x*x) == (i == h == x))
    for cap in (2*x*x-eps,2*x*x,2*x*x+eps):
        check(6, any(i*i+h*h <= cap for i,h in ((x,x),(f,p))) == (2*x*x <= cap))
    check(7, Z <= x <= max(f,p))
    check(8, f*f+p*p-2*((f+p)/2)**2 == (f-p)**2/2)

    def g(x,e):
        return v-a*x-e*e

    def y(x):
        return max(Z,g(x,q-x))

    for x in (lo-eps,lo,lo+eps,m,hi-eps,hi,hi+eps):
        e = q-x
        h = g(x,e)
        check(9, (w-y(x))**2 <= reward(h,y(x))-reward(h,w))
        check(10, (reward(h,w) >= max(reward(h,i) for i in (Z,w,y(x)))) == (w == y(x)))
        check(11, reward(e,e) >= reward(e,w) and reward(h,y(x)) >= reward(h,w))
        check(12, h == v-q*q+(q-a/2)**2-(x-(q-a/2))**2)
        check(14, h == r*r-(x-m)**2)
        check(15, e >= Z and y(x) == max(Z,r*r-(x-m)**2))
        check(16, g(x+eps,e) < h)
        check(17, g(x+eps,e-eps)-h == eps*(2*q-a-2*x-eps))
        check(19, (y(x)==Z) == (x<=lo or hi<=x))
        check(20, (y(x)>Z) == (lo<x<hi))
        if lo<=x<=hi:
            check(21,y(x)==(x-lo)*(hi-x))
        check(22,y(x)<=r*r)
        check(23,(y(x)==r*r)==(x==m))
        check(26,y(x)==y(2*m-x))
    check(13,a>Z and Z<v<q*q)
    for value in (q*q-m*m-eps,q*q-m*m,q*q-m*m+eps):
        check(18, (max(value-a*i-(q-i)**2 for i in (Z,m,q,-w))<=Z) ==
              (value-q*q+(q-a/2)**2<=Z))
    check(24,y(lo)<y(lo+eps)<y(m))
    check(25,y(m)>y(hi-eps)>y(hi))
    check(27,(y(min(f,p))==Z)==(f<=lo or p<=lo or (f>=hi and p>=hi)))
    check(28,y(min(m,lo))==y(min(lo,m))==y(hi)==Z and y(m)==r*r)

    d,b = [(Z,lo),(lo,lo+eps),(lo,hi),(hi-eps,hi),(hi,q),
           (m,m),(hi,hi),(lo,lo),(lo+eps,hi-eps),(Z,q)][j%10]
    s,u = (b,b+eps) if j%2 else (b+eps,b)
    middle = (d+b)/2
    nodes = {d,b,middle,clip(d,b,m),clip(d,b,lo),clip(d,b,hi)}
    for i,h in ((f,p),(middle,middle),(b,d),(d,d),(b,b),(b+eps,b+eps)):
        br = clip(d,s,h)
        check(29,(i-br)**2 <= pi(d,s,br,h)-pi(d,s,i,h))
        check(30,best(d,s,i,h,w)==(i==br))
        check(31,ne(d,s,u,i,h,w)==(i==h and d<=i<=b))
        check(32,ne(d,s,u,i,i,w)==(d<=i<=b))
    check(33,all(i==d for i in nodes if ne(d,s,u,i,i,w))==(b==d))
    check(34,pi(d,s,b,b)-pi(d,s,d,d)==(b-d)*(2*s-b-d))
    if d<b:
        check(35,all(pi(d,h,d,d)<pi(d,h,middle,middle) for h in (s,u)))
        check(36,all(pi(d,h,middle,middle)<pi(d,h,b,b) for h in (s,u)))
    check(37,pi(d,s,b,b)==pi(b,s,b,b))
    worst = clip(d,b,m)
    check(38,d<=worst<=b)
    for i in nodes:
        check(39,(i-worst)**2 <= (i-m)**2-(worst-m)**2)
        check(40,y(i)<=y(worst))
        check(45,4*i*i<=2*(s+u)*i)
        check(63,ne(d,s,u,i,i,w) and q-i>=Z and y(i)==max(Z,r*r-(i-m)**2))
    check(41,ne(d,s,u,worst,worst,w) and max(map(y,nodes))==y(worst))
    robust = all(y(i)==Z for i in nodes)
    check(42,robust==(b<=lo or d>=hi))
    check(43,any(y(i)==r*r for i in nodes)==(d<=m<=b))
    goal = (lo+eps,m,hi,hi+eps)[j%4]
    floor = max(goal,hi)
    check(44,(robust and min(nodes)>=goal)==(floor<=d))
    for cap in (4*floor**2-eps,4*floor**2,4*floor**2+eps):
        feasible = any(i>=goal and y(i)==Z and 2*(i+i)*i<=cap
                       for i in (lo,goal,hi,floor,q))
        check(46,feasible==(4*floor**2<=cap))

    t = (lo,lo+eps,m-eps,m,m+eps,hi-eps,hi)[(j//10)%7]
    k = (Z,H,O-eps,O,O+eps,F(2))[j%6]

    def loss(x):
        return (x-t)**2+k*y(x)

    # Optimize directly over piecewise quadratic extrema, including ties.
    trial = {Z,q,t,lo,m,hi,lo-eps,hi+eps,lo+eps,hi-eps,m-eps,m+eps,*nodes}
    if k!=O:
        trial.add(clip(lo,hi,(t-k*m)/(1-k)))
    values = {i:loss(i) for i in trial}
    low = min(values.values())
    opt = {i for i in trial if values[i]==low}
    inside = {i for i in trial if lo<=i<=hi}
    check(47,all((i-(lo-eps))**2+k*y(i)>Z for i in trial if i!=lo-eps)
          and y(lo-eps)==Z)
    check(48,loss(lo)<loss(lo-eps) and loss(hi)<loss(hi+eps))
    check(49,opt<=inside and low==min(values[i] for i in inside))
    i,h=sorted(inside)[1],sorted(inside)[-2]
    check(50,loss(i)-loss(h)==(i-h)*((1-k)*(i+h)-2*(t-k*m)))
    weak = (Z,H,O-eps)[j%3]
    for edge in (m-(1-weak)*r,m+(1-weak)*r):
        for target in (edge-eps,edge,edge+eps):
            a0=clip(lo,hi,(target-weak*m)/(1-weak))
            check(53,(a0==lo)==(target<=m-(1-weak)*r))
            check(54,(a0==hi)==(target>=m+(1-weak)*r))
            check(55,(y(a0)>Z)==(m-(1-weak)*r<target<m+(1-weak)*r))
    if k<O:
        a0=clip(lo,hi,(t-k*m)/(1-k))
        check(51,all((1-k)*(z-a0)**2<=loss(z)-loss(a0) for z in inside))
        check(52,opt=={a0})
    check(56,loss(i)-loss(lo)==(i-lo)*(2*(m-t)+(k-1)*(hi-i)))
    check(57,loss(h)-loss(hi)==(hi-h)*(2*(t-m)+(k-1)*(h-lo)))
    if k>=O and t<m:
        check(58,opt=={lo})
    if k>=O and t>m:
        check(59,opt=={hi})
    if t==m and k==O:
        check(60,opt==inside)
    if t==m and k>O:
        check(61,opt=={lo,hi})
    check(62, bool(opt))
    check(66,all(Z<=i<=q for i in opt))
    outputs={i for i in trial if d<=i<=b}
    for cap in (low-eps,low,low+eps):
        check(64,all(values[i]<=cap for i in outputs)==all(
              (i-t)**2+k*max(Z,g(i,q-i))<=cap for i in trial if ne(d,s,u,i,i,w)))
        check(65,any(ne(i,i,i,i,i,w) and values[i]<=cap for i in trial)==
              any(values[i]<=cap for i in trial if Z<=i<=q))
        check(67,any(values[i]<=cap for i in trial if Z<=i<=q)==(low<=cap))
    check(68,(max(values[i] for i in outputs)<=low)==(outputs<=opt))
    if d<b:
        check(69,(outputs<=opt)==(k==O and t==m and lo<=d and b<=hi))


def calibration():
    def pressure(x):
        return max(Z,84-10*x-(10-x)**2)

    rows=[]
    for x in map(F,(2,5,8)):
        rows.append((x,10-x,pressure(x),pi(F(2),F(8),x,x),pi(F(2),F(9),x,x),34*x))
    check(70,2**2+8**2==68 and 2*5**2==50 and 84-10*5-8**2==-30
          and 100-25+9==84 and 2*(10-5)==10)
    check(71,rows==[(2,8,0,28,32,68),(5,5,9,55,65,170),(8,2,0,64,80,272)]
          and all(ne(F(2),F(8),F(9),x,x,F(4)) for x,*_ in rows)
          and ne(F(8),F(8),F(9),F(8),F(8),F(4)))
    check(72,4*max(F(4),F(8))**2==256)
    cases=[]
    for t,k,x in [(4,H,3),(6,H,7),(4,2,2),(6,2,8),(5,1,5),(5,2,2),(5,2,8),(2,2,2)]:
        t,k,x=map(F,(t,k,x))
        cost=(x-t)**2+k*pressure(x)
        cases.append((t,k,x,pressure(x),cost))
        check(73,all(cost<=(i-t)**2+k*pressure(i) for i in [F(n,8) for n in range(81)]))
    check(74,max((x-5)**2+pressure(x) for x,*_ in rows)==9
          and (F(5)-5)**2+2*pressure(F(5))>9 and (F(8)-5)**2+2*pressure(F(8))==9
          and cases[0][-1]==F(7,2))
    check(75,all(counts[i]>0 for i in range(1,75)) and cases[1][-1]==F(7,2))
    src=Path(__file__).with_name("main.tex").read_text()
    printed=re.findall(r"^([0-9/ &]+)\\\\ % exact$",src,re.M)
    expected=rows+cases
    if len(printed)!=len(expected):
        raise ValueError("Incomplete numerical tables")
    for line,row in zip(printed,expected):
        check(75,tuple(F(field.strip()) for field in line.split("&"))==row)


if __name__=="__main__":
    for j in range(210):
        run(j)
    calibration()
    print(f"PASS {sum(counts.values())} exact checks, {len(counts)} results, zero failures")
