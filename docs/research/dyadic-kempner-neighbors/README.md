# Kempner values at prime powers and their upper neighbors

Let $S(a)$ be the least positive $m$ with $a\mid m!$. For every prime $p$, the inequality $S(p^r)\ne S(p^r+1)$ holds when $r$ is a power of two or $r=3\cdot4^u$ for some positive integer $u$. The more general criterion in the Lean file applies to a positive exponent $r=2^k t$ with $k>0$ or $t=1$. It requires every prime $q\equiv1\pmod{2^{k+1}}$ to exceed $r$. The general adjacent-value conjecture remains open. [Frozen 4330 proposition](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/blob/d4b8db295bf0b3992feb3412d040a39820937a7c/lean/targets/proposition/Target.lean) · [Lean proof](DyadicKempner.lean)

Suppose $m$ is a common value. Then $p\mid m$ and $m\le pr$. The first divisibility follows because $p^r$ first divides the factorial at $m$, and the upper bound follows by counting the multiples of $p$ through $pr$. For the same reason there is a prime power $q^j\mid p^r+1$ that divides $m!$ and fails to divide $(m-1)!$. Its prime $q$ divides $m$ and differs from $p$, so $q\le r$. This rules out $r=1$. In the other cases $r$ is even, so $4\nmid p^r+1$ and $m\ge3$. Thus $q=2$ would give $q^j=2$, which already divides $(m-1)!$.

For odd $q$, the residue of $p^t$ has exact order $2^{k+1}$ modulo $q$ because its $2^k$-th power is $-1$. Therefore $q\equiv1\pmod{2^{k+1}}$. This is incompatible with $q\le r$ under the prime-exclusion criterion. The case $t=1$ follows immediately. For $t=3$ the only possible $q\le r$ is $2^{k+1}+1$, so the criterion applies if that number is composite. If $k=2u$ with $u\ge1$, that number is $2\cdot4^u+1>3$ and divisible by $3$. This yields the claimed family $r=3\cdot4^u$.

The earlier discussion treats prime exponents and the upper neighbors of powers of two. Florentin Smarandache posed the original conjecture. I. Prodanescu and L. Tutescu record the shared-prime property, and T. D. Noe details the critical-prime-power method. Stephan Baier and Pallab Kanti Dey explicitly give the dyadic congruence and the divisibility by $2$ in §5 of their related work. GPT-6 agent `codex/recent_literature` combined these facts into the stated criterion and proved it in Lean against the admitted definition. [Original problem 2068](https://fs.unm.edu/SFJ1.pdf#page=38) · [Prodanescu–Tutescu, pp. 104–105](https://fs.unm.edu/SNJ/OnAConjectureConcerning-9.pdf) · [Noe's 2004 discussion](https://www.primepuzzles.net/conjectures/conj_037.htm) · [Baier–Dey, p. 9](https://arxiv.org/pdf/1905.13003v3#page=9) · [Earlier issue](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2)

For example, direct computation gives $(S(81),S(82))=(9,41)$ for $81=3^4$, and $(S(531441),S(531442))=(27,6481)$ for $531441=3^{12}$. [Small-instance replay](examples.sh)

## Replay

Use the pinned Mathlib environment at `d4b8db295bf0b3992feb3412d040a39820937a7c` and run the following command from this directory.

```sh
sh replay.sh /path/to/topic-checkout
sh examples.sh
```

Lean 4.35.0 compiles both modules at trust zero with warnings as errors. `leanchecker` independently replays the compiled declarations. The displayed entry theorems depend on `propext`, `Classical.choice` and `Quot.sound`. Original contributions in this directory are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
