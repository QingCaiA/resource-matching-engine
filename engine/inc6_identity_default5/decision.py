from fractions import Fraction as Q
from functools import lru_cache
from .wire import Undecided
def competitor(d,c,cap,strict,budget):
    # Decision recursion on residual budgets, independent of policy encoding and minimization.
    rule=d['rule']; layers=rule['layers']
    F={g:{d['bans'][i] for i in (0,1) if g&(1<<i)} for g in c}
    @lru_cache(None)
    def can(t,balance):
        budget[0]+=1
        if budget[0]>100000: raise Undecided('independent exclusion budget')
        if t==len(layers):
            return cap is None or all((z>0 if strict else z>=0) for _,z in balance)
        L=layers[t]
        for o in {L[i]['obs'] for i,_ in balance}:
            hidden=[(L[i],z) for i,z in balance if L[i]['obs']==o]
            for g,price in c.items():
                rem={}
                for node,z in hidden:
                    if node['ban'] in F[g]: break
                    exits=[e for e in node['edges'] if not e.get('cool') and set(e.get('fail',F[g]))==F[g]]
                    if not exits: break
                    for e in exits:
                        j=e['to']; left=0 if cap is None else z-price-Q(e.get('fee',0))
                        if j not in rem or left<rem[j]: rem[j]=left
                else:
                    if can(t+1,tuple(sorted(rem.items()))): break
            else: return False
        return True
    return can(0,tuple((i,cap) for i in rule['initial']))


