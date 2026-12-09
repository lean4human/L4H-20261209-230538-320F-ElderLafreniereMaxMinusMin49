# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Max-minus-min homomesy under rowmotion on interval-closed sets of two-chain products (Elder–Lafrenière–McNicholas–Striker–Welch, Conjecture 4.9)

## Original statement

    Let $m,n$ be positive integers and let $P=[m]\times[n]$. For an interval-closed set $I$ of $P$, put $M(I)=|\operatorname{Max}(I)|-|\operatorname{Min}(I)|$. Is $M$ $0$-mesic under rowmotion on $\operatorname{IC}(P)$ for every such $m,n$? Equivalently, does every rowmotion orbit $O$ of interval-closed sets satisfy $$\sum_{I\in O} M(I)=0\,?$$

## Source or original work

    Jennifer Elder, Nadia Lafrenière, Erin McNicholas, Jessica Striker, and Amanda Welch, Toggling, rowmotion, and homomesy on interval-closed sets, arXiv:2307.08520v2 (20 September 2023). §4.2, Conjecture 4.9, p. 28.

## Definitions and assumptions

    Here $[k]=\{1,\ldots,k\}$ has the usual order, and the product $[m]\times[n]$ has the coordinatewise order. A subset $I$ is interval-closed if $x,z\in I$ and $x\le y\le z$ imply $y\in I$. The family of all such sets, including the empty set, is denoted by $\operatorname{IC}(P)$.
    
    The toggle at $x$ reverses membership of $x$ when the resulting set is interval-closed, and otherwise fixes the set. Rowmotion applies each toggle once in the reverse order of any linear extension of $P$. The orbit of an interval-closed set consists of all distinct sets reached by iterating rowmotion, including the initial set.
    
    The sets $\operatorname{Max}(I)$ and $\operatorname{Min}(I)$ consist of the maximal and minimal elements within $I$ in the induced order. That is, a maximal element $a\in I$ satisfies that no $b\in I$ has $a<b$, and a minimal element $a\in I$ satisfies that no $b\in I$ has $b<a$. The difference of their cardinalities is taken in $\mathbb{Z}$. A statistic is $0$-mesic when its average over each orbit, $\frac{1}{|O|}\sum_{I\in O} M(I)$ in this case, is zero.
