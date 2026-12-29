"""Independent elementary numeric witnesses; not Lean verification."""
from fractions import Fraction as F
from math import sqrt,exp,log
def ck(name,condition):
 assert condition,name
 print(name,'PASS')
ck('PB2014Q10',(-1-1)<0 and (2-2)==0 and (1-1)==0)
ck('PB2014Q15',5*25+10*(-20)==5*(-25)+10*5 and F(5*625+10*400-5*625-10*25,2)==1875 and F(30,45)==F(2,3))
p=lambda t:60*t-F(86,5)*t*t+F(24,25)*t*t*t
v=lambda t:60-F(172,5)*t+F(72,25)*t*t
ck('PB2014Q16Q17',(p(0),p(5),v(0),v(5))==(0,-10,60,-40) and (60-40)*F(5,2)!=-10)
ck('PB2014Q18',F('17.8')*1000/(3*4*2)==F(2225,3) and 735<F('17.75')*1000/(F('3.005')*F('4.005')*F('2.005')) and F('17.85')*1000/(F('2.995')*F('3.995')*F('1.995'))<748)
ck('PB2014Q20',F('7.27')**2<F('52.88')<F('7.28')**2 and 38<F('.92')*62)
ck('PB2014Q36',10*(F(5)-10)==F(5)*(-10) and 10*(20+20)==20*20)
ck('PB2014Q38',F(9,3000)+F(9,1000)==F('.012') and .003<(.003+.009*exp(-1))<.012)
ck('PB2014Q48',F('1.70')**2<29*F('.3164')**2<F('1.71')**2)
ck('PB2014Q49',F(1,3)*3==1 and F(1,3)==1-2*F(1,3))
ck('PB2014Q50',50+F('.8')*50==90 and F('.6')*50==30 and F('.6')*90==54 and F('.6')**2/F('1.8')**2==F('.2')/F('1.8'))
ck('HazenPorosityCalibration',F('.16')+F(2,10)==F('.36') and 1+10*(F('.36')-F('.26'))==2)
ck('CarreauYogurtHalf',(1+15)**(-.25)==.5)
ck('RailwayOperativePMV',F('.174')*F('2.9665')/F('.174')-F('3.4665')==F('-.5') and F('.174')*F('3.4665')/F('.174')-F('3.4665')==0)
I10,I20,N,s1,s2,L,bg=2,3,2,.4,.2,1,.1
I1=I10*exp(-(N*s1+bg)*L); I2=I20*exp(-(N*s2+bg)*L)
ck('UrbanTwoBandAbsorbance',abs((log(I10/I20)-log(I1/I2))/(L*(s1-s2))-N)<1e-12)
K,R,C=1,.1,.013; Z=log(abs(.14-R)/C)/(2.5*K)
ck('QinghaiSecchiWindow',Z>0 and abs(log(abs(.14-(.28-R))/C)/(2.5*K)-Z)<1e-12 and abs(log(abs(.14-R)/C)/(2.5*Z)-K)<1e-12)
ck('MidilliDryingRange',exp(-2)-2<0 and exp(-2)+2>1)
nu=lambda R,P:.3+.62*R**.5*P**(1/3)/(1+(.4/P)**(2/3))**.25*(1+(R/282000)**.625)**.8
ck('BiogasChurchillBernstein',nu(1,1)<nu(4,1))
V=lambda k:2*sqrt(k)/(1+k)
ck('FiberModeVisibilityInverse',V(1)==1 and abs(1-V(4)**2-(1-4)**2/(1+4)**2)<1e-12)
x,y,a,b=F(1,2),F(1,3),F(2),F(5);w=x/(x+y)
ck('FoodThermalMixture',w*a+(1-w)*b-1/(w/a+(1-w)/b)==x*y*(a-b)**2/((x+y)*(x*b+y*a)))
A=F('0.16')*8000**2/(1000**2);vol=F(800);T=F('0.16')*vol/A
ck('SchroederRoomThreshold',T==vol*F(1000,8000)**2)
