from fractions import Fraction as F
from math import sqrt, log, exp, pi
def report(name,ok):
 assert ok,name;print(name,'PASS')
def eq(x,y):return abs(x-y)<1e-9*max(1,abs(x),abs(y))
g=lambda t:45+F(37,10)*t-2*t*t
report('PB2015Q09',g(F(37,40))>g(0) and g(F(37,40))>g(1)>g(0))
r=F(101325)*F(4,1000)/(F(831,100)*400)
report('PB2015Q19',F(12,100)<r<F(123,1000))
s=sqrt(3)/2;c=.5;x=s;y=1-c
report('PB2015Q24',eq(x*x+y*y,1) and eq(x*c+y*s,s) and eq(-x*s+y*c,-.5))
t=(88-sqrt(88**2-4*3*96))/6;a=6/t
report('PB2015Q32',1.13<t<1.14 and 5.2<a<5.4 and eq(3*t+a*(8-t)**2/2,128))
pts=[(20,5,-1),(35,-10,-4),(50,20,2)]
report('PB2015Q34',all(eq(q,10*(x-30)/(x-40)) and eq(m,20/(x-40)) for x,q,m in pts))
report('PB2015Q35',2*3<4*3 and (2*3)**2/F(5*2*2)==(4*3)**2/F(5*4*4))
report('PB2015Q38',all(27*(400+800*k)==5400*(2+4*k)==4320*(2+5*k)+2160 for k in range(4)))
T=(12.8+sqrt(12.8**2+1600))/2;c=20/T;s=sqrt(1-c*c)
report('PB2015Q40',27.3<T<27.5 and eq(T*s*s,12.8))
report('PB2015Q45',1/(F(1,12)+F(1,24))==8 and 72/F(8)==9 and F(72)*(-3)/2==-108)
report('PB2015Q48',F(-2,3)/2==F(-1,3) and F(-2,3)+F(5,3)==1)
k=2;S=.6;phi=.3
report('CementSorptivity',all(eq(S*sqrt(t)/(k*sqrt(t)),phi) for t in [1,4,9]))
xs=[1,2,3];A=.001;B=.0002;C=.00001
vals=[A+B*x+C*x**3 for x in xs]
d1=(vals[1]-vals[0])/(xs[1]-xs[0]);d2=(vals[2]-vals[1])/(xs[2]-xs[1])
report('SteinhartHartCalibration',eq((d2-d1)/((xs[2]-xs[0])*sum(xs)),C))
K=1;gamma=-.004;N=44;T=20;Tref=25;x=100;y=600
P=lambda w:K*w*(1+gamma*(T+(N-20)/800*w-Tref))
report('PVNOCTConcavity',eq(P((x+y)/2)-(P(x)+P(y))/2,K*(-gamma)*(N-20)*(x-y)**2/3200))
e=.05;f1=.2;f2=.25;B=2;alpha=.8;M1=1;M2=2
report('DoolittleWaldenHumidity',eq(alpha*B*(1/f1-1/f2),alpha*B*e*(M2-M1)/(f1*f2)))
f=1.45;n=1.33;R=lambda n:((n-f)/(n+f))**2;s=(f-n)/(f+n)
report('FresnelFruitInverse',eq(R(n),R(f*f/n)) and not eq(n,f*f/n) and eq(f*(1-s)/(1+s),n))
c=2;b=3;x=1;y=4;u=c+b*x;v=c+b*y
report('CassonChocolateCalibration',eq((v-u)/(y-x),b) and eq((u*y-v*x)/(y-x),c))
M=lambda a:.2*(a/(1-a))**.4
report('OswinPeaStarch',eq(M(.2)*M(.8),.04) and eq(M(.5),.2))
a=lambda L,t:1.38*L**2/(pi**2*t)
report('ParkerSurfaceThickness',eq(a(2,4),a(1,1)) and eq(a(2,1)/a(1,1),4))
report('OstwaldWineDensity',2<3 and 2*2>3*1)
report('RiverManningComparison',2/.07>1/.08 and 1*2/.07<3*1/.08 and 3>8*2/7)
print('20/20 independent sanity probes; not a substitute for kernel checks or source assumptions.')
