"""Independent clique search, exhaustive small cases and exact log bounds."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify_all as agent


def check(t, n, witness):
    if len(set(witness)) != len(witness) or not all(1 <= x <= n for x in witness):
        raise ValueError("Invalid vertex list")
    for a, b in combinations(witness, 2):
        delta = abs(a-b)
        if delta >= t and a % delta == 0:
            raise ValueError((t,n,a,b))


def all_sizes(t, n):
    # A clique of mutually compatible vertices is an admissible set.
    compat = [sum(1 << (b-1) for b in range(1, n+1)
                  if a != b and (abs(a-b) < t or a % abs(a-b)))
              for a in range(1, n+1)]

    def can_extend(mask, need):
        # Greedily color the compatibility graph. One clique vertex per color.
        if not need:
            return True
        if mask.bit_count() < need:
            return False
        order, colors, left, k = [], [], mask, 0
        while left:
            group = left
            k += 1
            while group:
                i = group.bit_length() - 1
                left ^= 1 << i
                group &= left & ~compat[i]
                order.append(i)
                colors.append(k)
        while order and colors.pop() >= need:
            i = order.pop()
            if can_extend(mask & compat[i], need-1):
                return True
            mask ^= 1 << i
        return False

    # Adding one vertex raises the maximum iff it can extend a previous maximum.
    size = 0
    for i in range(n):
        size += can_extend(((1 << i) - 1) & compat[i], size)
        yield size


def main():
    for t, n in [(1,40),(2,80),(3,60),(4,60)]:
        bb = agent.exact_max_prefix_branch_and_bound(t,n)
        for k, expected in enumerate(all_sizes(t,n),1):
            for value, witness in [bb[k], agent.exact_max_card_cpsat(t,k)]:
                check(t,k,witness)
                if value != expected or len(witness) != expected:
                    raise RuntimeError((t,k,expected,value,witness))
        print(t,n,expected,'OK', flush=True)
    for t in (2,3,4,5,10):
        full = agent.erdos_lower_set(1000)
        check(t,1000,full)
        for n in range(1,1001):
            a = agent.erdos_lower_set(n)
            if a != [x for x in full if x<=n] or len(a)!=(n+1)//2+n.bit_length()//2:
                raise RuntimeError((t,n))
    print('5000 lower prefixes and 240 optimum sizes with 480 witnesses passed.')


def constants():
    # Lower sums for ln n and an upper bound for ln 10 by geometric tail.
    def series(n):
        z=Fraction(n-1,n+1)
        total=sum(2*z**k/k for k in range(1,31,2))
        return total, total+2*z**31/(31*(1-z*z))
    l2=series(2)[0]
    def lo(n):
        h=n.bit_length()-1
        return h*l2+series(Fraction(n,2**h))[0]
    b0=3*l2
    b=2*lo(774)+2*b0+10
    a=80*(2*lo(385)+2*lo(12)+b0+2*b+20)
    assert 20*(a+b+b0+20)>65000*series(10)[1]
    print('C_main(2) >= N_0(2) > 10^65000 by rational log bounds')


def exhaustive():
    n = 16
    tested = nonzero = certs = 0
    for t in range(1,10):
        forbidden = [(1 << (k*d-1)) | (1 << ((k+1)*d-1))
                     for d in range(t,n//2+1) for k in range(1,n//d)]
        maxima = [0]*(n+1)
        for mask in range(1 << n):
            a = {x for x in range(1,n+1) if mask & (1 << (x-1))}
            valid = not any(mask & e == e for e in forbidden)
            assert agent.is_valid_set(t,n,a)[0] == valid, (mask,t)
            tested += 1
            if not valid:
                continue
            i = mask.bit_length()
            maxima[i] = max(maxima[i], len(a))
            if mask.bit_count() >= 5 and not mask & 0x5555:
                even = sorted(a)
                weights = agent.rational_surrogate_weights(t,n,even)
                passed, msg, loss = agent.verify_weight_certificate(t,n,a,weights)
                assert passed, (msg,t,a)
                assert loss == sum(max(Fraction(0),1-sum(w for (y,z),w in weights.items() if y==x)) for x in a)
                certs += 1
                nonzero += bool(weights)
        for i, size in enumerate(all_sizes(t,n),1):
            assert max(maxima[:i+1]) == size, (t,i,size)
    print("16 vertices, t=1..9, predicate comparisons",tested,"prefix maxima",9*n)
    print("Additional Fraction certificates",certs,"with non-empty weights",nonzero,flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run the additional checks without -O so assertions are active.')
    main()
    constants()
    exhaustive()
