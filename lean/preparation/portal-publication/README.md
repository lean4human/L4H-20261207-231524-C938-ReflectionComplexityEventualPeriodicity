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
