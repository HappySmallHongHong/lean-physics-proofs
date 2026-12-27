"""Independent arithmetic witnesses (not Lean proofs, not physical experiments)."""
from fractions import Fraction as F
from math import sqrt, log, exp, asin, sin, pi
from math import isclose
def check(label, cond):
 assert cond,label
 print('PASS',label)
# Float checks are labelled separately from exact fractions below.
rho,V,g,m,q1,q2=F(1),F(2),F(10),F(1),F(1,2),F(1,2)
B1=rho*V*q1*g; B2=rho*V*q2*F(11,10)*g
check('01 buoyancy exact: constant fraction, effective weight increases',B1==m*g and B2==F(11,10)*B1 and B2>B1)
a=(0,-1,0); b=(1,0,0)
cross=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
check('02 right-handed cross product exact',cross(a,b)==(0,0,1))
f,N,g,c=F(1),F(2),F(3),F(1,10); H=f*f/(N*c)
image=lambda u:f*u/(u-f)
blur=lambda u:(f/N)*abs(image(g)/image(u)-1)
lo=g*H/(H+g-f); hi=g*H/(H-(g-f))
check('03 near/far exact thresholds and focus',blur(lo)==c and blur(hi)==c and blur(g)==0 and blur(F(2))>c)
coef=sqrt(2*log(2))/pi; w1=coef;w2=2*coef
check('04 arcsin endpoint and monotonicity float',isclose(asin(coef/w1),pi/2) and isclose(w2*sin(asin(coef/w2)),coef) and asin(coef/w2)<asin(coef/w1))
m,M,L,v=F(3),F(4),F(2),F(2); eff=M+2*m/3
check('05 affine kinetic integral exact, mass addition', F(1,2)*m*v*v/3==2 and eff==6)
H,L,D=F(4),F(1),F(1)
for tag,M in [('regime a',F(3)),('regime b',F(9,4)),('regime c',F(3,2))]:
 wp,wm=(H-M)*D,(M-L)*D; ep,em=1-M/H,1-L/M
 check('06 '+tag,(wp<=wm and ep<em) if tag.endswith('a') else (wp>wm and ep<em if tag.endswith('b') else wp>wm and ep>=em))
# Rational efficiency toy only, fixed coefficients, nonempirical.
Z,H,C,D=F(1),F(4),F(2),F(2)
eta=lambda x:Z*D*x/(x*x+(2+Z*H)*x+1+Z*(H+C)/2)
check('07 rational maximum exact fixed parameters',eta(F(2))>eta(F(1)) and eta(F(2))>eta(F(3)) and eta(F(2))==(D/H)*(2-1)/(2+C/H))
T=sqrt(16/5); h=lambda d:16-5*(T-d)**2
check('08 ideal fall threshold float',3.376<h(.2)<3.378 and h(0)<h(.2)<h(T))
Jsc,J0,a=1,1,1; V=log(2)
cur=lambda x:Jsc-J0*(exp(x)-1)
check('09 ideal diode endpoints/interior float',isclose(cur(V),0,abs_tol=1e-14) and cur(0)==Jsc and 0<(V/2)*cur(V/2)<Jsc*V)
A=F(39083,10000000); B=F(-5775,10000000000)
check('10 RTD branch coefficient exact',A+2*B*850>0 and 1+A*100+B*100**2>1)
moist=lambda a:F(2)*a/((1-a)*(1-a+2*a))
check('11 GAB valid branch, zero and monotonic exact',moist(F(0))==0 and moist(F(1,4))<moist(F(1,2)))
absorp=lambda r,x:4*r/((1+r)**2+x*x)
check('12 passive absorption endpoints exact',absorp(F(0),F(1))==0 and absorp(F(1),F(0))==1 and 0<absorp(F(2),F(1))<1)
check('13 ticker arithmetic exact',F(60)*sum(map(F,['.055','.065','.055','.070','.060']))/5==F('3.66'))
r,c,f=F(2),F(-1,4),F(1,2); w=r*c; cb=r*f*c+f-1
check('14 wetting valid cosine, strict exact',-1<=cb<w<=1 and w-cb==(1-f)*(1+r*c))
T=300;e1,e2=.8,.8;K=-1000
Tr=lambda A,B:1/(1/T+log(A/B)/K)
check('15 Wien bias sign float',isclose(Tr(e1,e2),T) and Tr(.9,.8)>T)
shift=lambda d:-F(2)*d/(3+d)
check('16 WLF exact inverse, ref, monotonic',shift(0)==0 and shift(1)<shift(0) and -3*shift(1)/(2+shift(1))==1)
alpha,I,P,th,R=F(1),F(5,4),F(3),F(1,2),F(1)
disc=(alpha*I+P)**2-4*I*alpha*th*P
check('17 photosynthesis exact nonvacuity',disc==F(13,4)**2 and (alpha*I+P-F(13,4))/(2*th)==R and I==R*(P-th*R)/(alpha*(P-R)))
A,B,d=F(2),F(1),F(1,2)
check('18 VFT approximation residual exact', A*d/(1-B/A*d)-(A*d+B*d*d)==(B*B/A)*d**3/(1-B/A*d))
x,y,Q=F(2),F(1),F(3); X=2*Q*x/(x+y);Y=2*Q*y/(x+y)
check('19 isolated sphere charge exact',X+Y==2*Q and X*y==Y*x and X>Q>Y)
x=F(10); sg=145/(145-(x+F('1.6'))/F('1.905')); sugar=x*sg*10*F('.9982')
check('20 Brix valid calibration rational round-trip',(145*F('1.905')-F('1.6'))*sugar/(sugar+145*F('1.905')*10*F('.9982'))==x)
# Deliberately outside intended physical domain; illustrates guard rationale, not failed theorem.
check('DOMAIN probe Johal M>H gives negative output in extension',F(4)-F(5)<0)
check('DOMAIN probe negative travel sum not speed',F(60)*(-F(1))/5<0)
check('DOMAIN probe RTD negative T outside positive-temperature source range',F(39083,10000000)+2*F(-5775,10000000000)*(-100)>0)
