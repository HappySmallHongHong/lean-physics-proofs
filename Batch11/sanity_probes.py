"""Independent arithmetic probes, not Lean or experiments."""
from fractions import Fraction as F
from math import pi,sin,cos,log,exp,sqrt,isclose
def check(name,*tests):
 assert all(tests),name
 print(name, 'PASS',len(tests),'assertions')
# Physical positive nondegenerate inputs; numeric trig is not kernel certification.
check('Q07', (F(1,2)/F(1,2)**2)==2,(F(1,4)/F(1,2)**2)==1)
check('Q16',isclose(pi/2,pi/2),isclose((2*pi)**2,2*pi*2*pi))
check('Q20',5*4==4*5,10*(3*4-2*5)==20)
m1,m2=F(2),F(3,2)
check('Q34',5/m1<5/m2,7*m1<=13*m2,25/(2*m1)+25/(2*m2)<64/(2*m1)+4/(2*m2))
check('Q31',6==2+4,4==2*2,10==6+4,5<6,5>4)
robot=lambda t:F(17,4)*t*t if t<=F(30,17) else 15*t-F(225,17)
car=lambda t:F(14,5)*t*t if t<=F(125,28) else 25*t-F(3125,56)
lead=lambda t:robot(t)-car(t)
t=F(75,28)
check('Q36',F('6.8')<lead(t)<F('6.9'),all(lead(F(k,100))<=lead(t) for k in range(1001)))
d=(F(3,500))**(1/3)
check('Q37Q38', 20+1000*10*F(3,500)==80,F(20,80)==F(1,4),.181<d<.183)
c,s=cos(55*pi/180),sin(55*pi/180); V=17/c;T=85*s/(49*c)
check('Q39Q40 approximate',.573<c<.575,.818<s<.820,29.5<V<29.7,2.46<T<2.49)
check('Q48',log(2)<1,2.5>1.5,2.5>0,2.5>-1.25)
M,L,g,c=F(3),F(6),F(10),F(1,2)
w2=3*g*c/L;v2=w2*(L/6)**2
check('Q50',v2==g*L*c/12,v2<g*L/12,(M*L**2/12+M*(L/6)**2)*w2/2==M*g*L*c/6)
a,p,q,p0,tau=30,80,100,101.325,.2
denom=sin(a*pi/180)+.50572*(6.07995+a)**(-1.6364)
mass=lambda p:p/(p0*denom);tr=lambda p:exp(-mass(p)*tau)
check('KastenYoung approximate',0<mass(p)<mass(q),0<tr(q)<tr(p),isclose(log(tr(p)/tr(q)),(q-p)*tau/(p0*denom)))
a,b,T,h=17.62,243.12,20,.60
gamma=log(h)+a*T/(b+T);Td=b*gamma/(a-gamma)
check('Magnus approximate',Td<T,isclose(T-Td,-(b+T)*log(h)/(a-gamma)),isclose(b*(a*T/(b+T))/(a-a*T/(b+T)),T))
pr,pl,sr,sl=6,2,3,2
cc=F(pl,pr)*F(sr,sl)
check('Jurin',cc==F(1,2),-1<=cc<=1, -pr*sl<=pl*sr<=pr*sl)
R=F(1,2);trans=lambda x:(1-R)**2/((1-R)**2+4*R*x)
check('FabryPerot',trans(0)==1,trans(1)==F(1,9),trans(1)<trans(F(1,2))<trans(0))
water=lambda x:(-530+292*x-F(55,10)*x*x+F(43,1000)*x*x*x)*F(1,10000)
check('Topp',0<water(F(3))<water(F(40))<1,all(water(F(x))<water(F(x+1)) for x in range(3,40)))
r0,tau,theta,eta,V,R,T=F(2,5),3,2,1,2,1,1
r=r0/(1+F(tau,theta))
check('Perrin',0<r<r0,tau*r/(r0-r)==theta,R*T*tau*r/(eta*(r0-r))==V)
D,K,d,eps,tau,delta=3,2,4,F(1,2),2,3
kw=lambda x:F(eps,tau)*F(D*K*x,D+K*x)/delta
check('Bosanquet',1/kw(d)==F(tau*delta,eps)*(F(1,D)+F(1,K*d)),1/kw(d)-1/kw(2*d)==F(tau*delta,2*eps*K*d))
k,u,v=F(396,10),2,4
corr=lambda t:k/t+F(6,10)
check('GibbsThomson',corr(u)>corr(v)>F(6,10),(corr(u)-F(6,10))/(corr(v)-F(6,10))==F(v,u))
t,t0,sl,sm=300,273.15,194,115
norm=lambda S:(t0+S)/(t+S)*(t/t0)**1.5
check('Sutherland approximate',norm(sl)/norm(sm)>1,isclose(norm(sl)/norm(sm),(t0+sl)*(t+sm)/((t+sl)*(t0+sm))))
elec=lambda s:(1.5+exp(-abs(s)/116))*1e-8*1e5*300
check('Wiedemann approximate',1.5e-8*1e5*300<elec(116)<elec(0),isclose(elec(0),2.5e-8*1e5*300))
print('20 source-model witness groups')
