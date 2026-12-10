# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Frid’s Conjecture 2 on the palindromic length of Fibonacci prefixes

## Original statement

    Let $f=abaababaabaab\cdots$ be the infinite Fibonacci word, the fixed point beginning with $a$ of the substitution $a\mapsto ab$, $b\mapsto a$. Write $f[0:n]$ for its first $n$ letters. For a finite word $w$, let $\operatorname{PL}(w)$ be the smallest number of nonempty palindromes whose concatenation is $w$.
    
    For each integer $k\ge 1$, let $N_k$ be the value of the Zeckendorf numeral $(100)^{2k-1}101$. The numeral consists of $2k-1$ copies of the block $100$, followed by $101$. Its digits are written most significant first, with weights $1,2,3,5,\ldots$ from right to left.
    
    Prove or disprove Frid’s Conjecture 2. For every integer $k\ge 1$,
    $$
    \operatorname{PL}\bigl(f[0:N_k]\bigr)>2k.
    $$

## Source or original work

    Anna E. Frid, “Representations of palindromes in the Fibonacci word,” Numeration 2018 Book of Abstracts, Paris, 22–25 May 2018, pp. 9–12. Printed p. 12 (PDF p. 17), Conjecture 2 and the paragraph immediately following it.

## Definitions and assumptions

    The Fibonacci word starts with a. Zeckendorf digits are weighted by the Fibonacci sequence that starts with 1 and 2 at the two rightmost positions.
