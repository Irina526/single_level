# Linear prices g_l per unit of size, normal tails, union bound: compare (a) exact saving rho*G - min{g's : sum Phibar(s_l) <= eps} with (b) the closed form W*KL(w-shares || risk shares), w_l = g_l / hazard(rho)
import numpy as np
from scipy.stats import norm
from scipy.optimize import brentq
rg=np.random.default_rng(0)
def best(g,eps):                                   # g_l = mu*phi(s_l): solve for mu so that the budget is used
    def s(mu): return np.sqrt(np.maximum(-2*np.log(np.maximum(g,1e-300)/mu*np.sqrt(2*np.pi)),0))
    f=lambda lm: norm.sf(s(np.exp(lm))).sum()-eps; hi=np.log(g.max())+60; lo=np.log(g.max()*np.sqrt(2*np.pi)); lm=brentq(f,lo,hi); return s(np.exp(lm))
print('L eps spread | rho | exact saving % of protection cost | KL formula % | cap: one limit only %')
for L in (3,13,50):
    for eps in (.1,.01):
        rho=norm.isf(eps/L); lam=norm.pdf(rho)/norm.sf(rho)
        for sp in (.5,1.,2.):
            a=[]
            for _ in range(200):
                g=np.exp(sp*rg.normal(size=L)); s=best(g,eps); G=g.sum(); w=g/lam; p=w/w.sum(); kl=(p*np.log(p*L)).sum(); a.append((1-(g@s)/(rho*G),w.sum()*kl/(rho*G)))
            a=np.array(a); print(L,eps,sp,'| %.2f | %.2f | %.2f | %.1f | worst formula error %.2f'%(rho,*(100*a.mean(0)),100*(1-norm.isf(eps)/rho),100*np.abs(a[:,0]-a[:,1]).max()))
