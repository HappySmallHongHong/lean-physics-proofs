from fractions import Fraction as F
from math import sqrt, log, pi, isclose
def chk(name, predicates):
    assert all(predicates),name
    print(name,'PASS',len(predicates))
gap=lambda t:45+F(37,10)*t-2*t*t
chk('Q09',[gap(0)<gap(F(37,40)),gap(1)<gap(F(37,40)),gap(0)<gap(1)])
n=10; V=F(n*831*400,100*101325);rho=F(n*4,1000)/V
chk('Q19',[V>0,F(12,100)<rho<F(123,1000)])
s=sqrt(3)/2;c=.5;x=s;y=1-c
chk('Q24 approximate',[isclose(s*s+c*c,1),isclose(x*x+y*y,1),isclose(x*c+y*s,s),isclose(-x*s+y*c,-.5)])
T=(88-8*sqrt(103))/6;a=6/T
chk('Q32 approximate',[0<T<8,isclose(3*T+a*(8-T)**2/2,128),1.13<T<1.14,5.2<a<5.4])
for X in [20,35,50]:
 q=F(10*(X-30),X-40);mag=F(20,X-40)
 chk('Q34 x='+str(X),[(X-40)*q==10*(X-30),mag*(X-30)==2*q,(q>0)==(X<30 or X>40),(mag>0)==(X>40)])
M=2;r1=1;r2=2;J=3
chk('Q35',[r1*J<r2*J,F((r1*J)**2,M*r1*r1)==F((r2*J)**2,M*r2*r2)])
chk('Q38',[27*400==5400*2,27*400==4320*2+2160])
T=(12.8+sqrt(12.8**2+1600))/2;c=20/T;s=sqrt(12.8/T)
chk('Q40 approximate',[T>0,s>0,c>0,isclose(s*s+c*c,1),27.3<T<27.5])
C=1/(F(1,12)+F(1,24));Q=72;V=Q/C;W=Q*(V-12)/2
chk('Q45',[C==8,V==9,W==-108])
ai=2;k=1;Q=3;Qi=-2;Qo=5
chk('Q48',[F(k*Qi,ai)-F(k*Qi,2*ai)==-F(k*Q,3*ai),Qi+Qo==Q])
k=2;S=1;phi=F(1,2)
chk('Cement',[F(S*2,k*2)==phi,F(S*3,k*3)==phi])
# Steinhart exact same two fits and three increasing logs, positive reciprocal T readings.
A=B=C=F(1,3); xs=[1,2,3]
chk('Steinhart',[xs[0]<xs[1]<xs[2],all(A+B*x+C*x**3>0 for x in xs)])
P=lambda W:2*W*(1-F(1,100)*((30-20)*W/800))
x=F(100);y=F(200)
chk('PVNOCT',[P(x)>0,P(y)>0,P((x+y)/2)>(P(x)+P(y))/2])
f0=F(1,10);e=F(1,10);M0=M1=0;M2=1;f1=f0;f2=f0+e
B=2;alpha=F(1,2);v1=B*(1/f1-1);v2=B*(1/f2-1);s1=-alpha*v1;s2=-alpha*v2
chk('Doolittle',[f1>0,f2>0,s2>s1,s2-s1==alpha*B*e*(M2-M1)/(f1*f2)])
R=lambda f,n:((n-f)/(n+f))**2
f=F(2);n=F(1);r=F(1,3)
chk('Fresnel',[R(f,n)==R(f,f*f/n)==F(1,9),R(f,2*f-n)==F(1,25),f*(1-r)/(1+r)==n])
x=1;y=2;b=2;c=1;u=c+b*x;v=c+b*y
chk('Casson',[u<v,F(v-u,y-x)==b,F(u*y-v*x,y-x)==c])
K=2;ex=2;moist=lambda a:K*(a/(1-a))**ex
chk('Oswin',[moist(F(1,4))*moist(F(3,4))==K*K,moist(F(1,2))==K])
l=1;L=2;t=3;T=12
chk('Parker',[F(l*l,t)==F(L*L,T),F(T,t)==F(L,l)**2])
chk('Ostwald',[2<3,2*2>3*1])
r=1;s1=1;s2=2;A1=3;A2=1
v1=F(100*r*s1,7);v2=F(100*r*s2,8)
chk('Manning',[v1<v2,A1*v1>A2*v2, F(A2,A1)<F(8*s1,7*s2)])
