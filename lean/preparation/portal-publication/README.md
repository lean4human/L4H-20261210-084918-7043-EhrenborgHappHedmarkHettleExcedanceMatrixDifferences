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

## Source attribution

Authors: Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle

Location: Question 9.10, printed p. 22 (PDF p. 22). The quotient is equation (8.1) on p. 18 and its matrix is Definition 8.1 on p. 19.

Ehrenborg, Happ, Hedmark and Hettle posed Question 9.10 and proved the one-variable rightmost-column formula in Theorem 2.6 and Proposition 8.4. Carlitz and Scoville gave an equivalent coefficient generating function in 1975. The fixed TrureTuring archive gives the averaged two-difference construction and a written proof. Its Lean theorem matrix_entry covers every admissible row and column for all nonnegative m and n.

Previous manuscript commit: `913c93534bf4772c367a42674cc03fd378d54b01`

## 中文题面

设 $a,b$ 是代数 $\mathbb{Z}\langle a,b\rangle/(ba-ab-a-b)$ 的生成元。对任意非负整数 $m,n$，令 $E(m,n)$ 为恰含 $m$ 个 $a$ 和 $n$ 个 $b$ 的所有词之和。将 $E(m,n)$ 按有序基展开，其中 $a^i b^j$ 的系数 $c^{m,n}_{i,j}$ 是超位矩阵 $M(m,n)$ 的第 $(i,j)$ 项。

在 $\mathbb{Q}[s,t,X,Y]$ 上令 $\Delta_X f=f(s,t,X+1,Y)-f(s,t,X,Y)$，$\Delta_Y f=f(s,t,X,Y+1)-f(s,t,X,Y)$。定义
$$
D_{s,t} f=(sX+tY)f+\frac{X+Y}{2}\bigl(s\Delta_Y f+t\Delta_X f\bigr).
$$
任意超位矩阵的每一项是否都满足
$$
c^{m,n}_{i,j}=[X^iY^j s^m t^n]\,D_{s,t}^{\,m+n}(1)
\qquad(0\le i\le m,\ 0\le j\le n)?
$$
方括号表示提取指定单项式的系数。
