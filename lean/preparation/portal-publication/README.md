# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Allouche et al.’s Conjecture 27 on reflection complexity and eventual periodicity

## Original statement

    Let $x=(x_i)_{i\ge 0}$ be a one-sided infinite word over a finite alphabet $A$. For $n\ge 0$, let $\mathrm{Fac}_x(n)$ consist of all length-$n$ contiguous factors occurring in $x$. For $u,v\in\mathrm{Fac}_x(n)$, set $u\sim_r v$ if $v=u$ or $v=u^R$, where $u^R$ reverses the order of the letters of $u$. Define $r_x(n)=|\mathrm{Fac}_x(n)/{\sim_r}|$. Each class is counted if at least one of its orientations occurs, and the empty factor gives $r_x(0)=1$.
    
    Prove or disprove that for every such $x$,
    $$
    \bigl(\exists n\in\mathbb{N}_0,\ r_x(n)=r_x(n+2)\bigr)
    \quad\Longleftrightarrow\quad
    \bigl(\exists N\in\mathbb{N}_0,\ \exists p\ge1,\ \forall i\ge N,\ x_{i+p}=x_i\bigr).
    $$

## Source or original work

    Allouche, Campbell, Li, Shallit and Stipulanti, The reflection complexity of sequences over finite alphabets, arXiv:2406.09302v4, Conjecture 27. Theorem 39 in the same paper gives equality for all sufficiently large lengths when the word is eventually periodic. Dvořáková and Pelantová establish the converse in Reflection on the reflection complexity, arXiv:2511.12358v1, Theorem 10, including length zero.

## Definitions and assumptions

    The alphabet $A$ is finite and $x$ is a one-sided infinite word indexed by $\mathbb{N}_0=\{0,1,2,\ldots\}$. All factor lengths, including the possible witness, lie in $\mathbb{N}_0$.

## Source attribution

Authors: Jean-Paul Allouche, John M. Campbell, Shuo Li, Jeffrey Shallit, Manon Stipulanti

Location: §3, Conjecture 27, p. 15. Definitions 1 and 3 and §2 fix the conventions.

Jean-Paul Allouche, John M. Campbell, Jeffrey Shallit and Manon Stipulanti posed the claim in June 2024 as Conjecture 24 of arXiv:2406.09302v1. Shuo Li joins the byline in v3, where the claim is Conjecture 25. The five-author v4 renumbers it as Conjecture 27. Theorem 39 of v4 proves that eventual periodicity implies eventual equality across each parity, and Theorem 25 gives a partial converse. Lubomíra Dvořáková and Edita Pelantová prove the full characterization in Theorem 10 of arXiv:2511.12358v1, explicitly covering length zero.

Previous manuscript commit: `435546b2fe6278a070c9fbf605bb904d732f36c9`

## 中文题面

设 $x=(x_i)_{i\ge 0}$ 是有限字母表 $A$ 上的单侧无限词。对每个 $n\ge0$，令 $\mathrm{Fac}_x(n)$ 为 $x$ 中实际出现的所有长度为 $n$ 的连续因子。对 $u,v\in\mathrm{Fac}_x(n)$，当 $v=u$ 或 $v=u^R$ 时，记 $u\sim_r v$，其中 $u^R$ 表示将 $u$ 的字母次序反转。定义反射复杂度 $r_x(n)=|\mathrm{Fac}_x(n)/{\sim_r}|$。只要等价类中的一种方向实际出现，该类就计数一次。空因子给出 $r_x(0)=1$。

证明或否证对每个这样的 $x$ 都有
$$
\bigl(\exists n\in\mathbb{N}_0,\ r_x(n)=r_x(n+2)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\exists N\in\mathbb{N}_0,\ \exists p\ge1,\ \forall i\ge N,\ x_{i+p}=x_i\bigr).
$$
