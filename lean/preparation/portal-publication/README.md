# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two forward differences for the excedance matrix (Ehrenborg et al., Question 9.10)

## Original statement

    Let $a,b$ be the generators of $\mathbb{Z}\langle a,b\rangle/(ba-ab-a-b)$. For nonnegative integers $m,n$, let $E(m,n)$ be the sum of all words containing exactly $m$ copies of $a$ and $n$ copies of $b$. The entry $c^{m,n}_{i,j}$ of the excedance matrix $M(m,n)$ is the coefficient of $a^i b^j$ in the ordered basis expansion of $E(m,n)$.
    
    On $\mathbb{Q}[s,t,X,Y]$ put $\Delta_X f=f(s,t,X+1,Y)-f(s,t,X,Y)$ and $\Delta_Y f=f(s,t,X,Y+1)-f(s,t,X,Y)$. Define
    $$
    D_{s,t} f=(sX+tY)f+\frac{X+Y}{2}\bigl(s\Delta_Y f+t\Delta_X f\bigr).
    $$
    Is it true that every entry of every excedance matrix is given by
    $$
    c^{m,n}_{i,j}=[X^iY^j s^m t^n]\,D_{s,t}^{\,m+n}(1)
    \qquad(0\le i\le m,\ 0\le j\le n)?
    $$
    Here the brackets extract the coefficient of the indicated monomial.

## Source or original work

    Richard Ehrenborg, Alex Happ, Dustin Hedmark and Cyrus Hettle, Box polynomials and the excedance matrix, arXiv:1708.09804v1, 31 August 2017. Question 9.10 (p. 22), equation (8.1) (p. 18) and Definition 8.1 (p. 19).

## Definitions and assumptions

    The rows and columns start at zero, and $m=0$ or $n=0$ is allowed. The empty word is $1$. The shifts hold $s,t$ fixed, and the zeroth iterate is the identity. The integral entries are read in $\mathbb{Q}$ in the coefficient identity.
