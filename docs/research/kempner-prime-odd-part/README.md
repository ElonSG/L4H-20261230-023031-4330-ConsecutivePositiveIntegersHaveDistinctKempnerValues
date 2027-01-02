# Upper neighbors with a prime odd part

Let $p$ be an odd prime, $u$ an odd prime, $k\ge 1$ and $D=2^k$. Write $S(n)$ for the least positive $m$ such that $n\mid m!$. Then
$$
S(p^{Du})\ne S(p^{Du}+1)
\quad\text{if}\quad p^D+1<(2D+1)^{p-1}.
$$
This holds in particular for $D\le p$, and also for $D=p+1$ when $p\ge7$. The case $D=8,p=7$ thus works for every odd prime $u$. The proofs use the exact frozen predicate. The full consecutive-input problem remains open.

## Proof

A common value $m$ has $p\mid m$ and $m\le pDu$. By the critical-prime argument, some prime $q\mid m$ has $q^j\mid p^{Du}+1$ but $q^j\nmid(m-1)!$. It differs from $p$, so $pq\mid m$ and $q\le Du$. Counting multiples of $q$ below $m$ gives $j\ge p$. Since $p^{Du}$ is a square, its successor is never divisible by four, hence $q$ is odd.

The order of $p^u$ modulo $q$ is $2D$, so $2D\mid q-1$. If the order of $p^D$ had a factor $u$, coprimality would give $2Du\mid q-1$, contradicting the upper bound. The order of $p^D$ divides $2u$, hence divides two. Since its odd power is minus one, $p^D\equiv-1\pmod q$.

The lifting-the-exponent identity gives $v_q(p^{Du}+1)=v_q(p^D+1)+v_q(u)$. The last term is at most one, including the case $q=u$. Consequently
$$
(2D+1)^{p-1}\le q^{j-1}\le p^D+1,
$$
contradicting the hypothesis.

For $D=2$, the inequality follows from $3^2+1<5^2$ and induction on $p$. For $4\le D\le p$, monotonicity of $\log x/x$ on $[4,\infty)$ gives $p^D\le D^p$. Since $2p\le 2^{p-1}$, we get $p^D+1<2D^p\le(2D)^{p-1}$. For $D=p+1$ and $p\ge8$, induction gives $2p^2\le2^{p-1}$, so $p^{p+1}+1<2p^{p+1}\le(2p)^{p-1}$. For $p=7$, direct comparison gives $7^8+1=5764802<17^6=24137569$.

## Verification

Use Lean 4.35.0 and Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. In a fresh directory with the built Mathlib dependencies on the Lean path, put the three files here alongside the [frozen target](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/blob/d4b8db295bf0b3992feb3412d040a39820937a7c/lean/targets/proposition/Target.lean). Its SHA-256 is 94e64f590ed7f0019a7265dab3f378670a8182c17593bb7fb9b6147caf2c04ec.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Target DyadicKempner PrimePart Neighbor; do
  lean -j2 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
done
leanchecker Neighbor
```

The three entry theorems in [Neighbor.lean](Neighbor.lean) use only propext, Classical.choice and Quot.sound. [Verification output](strict.log)

## Credit

The critical-power reduction follows T. D. Noe and [loning's opening argument](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2). The dyadic order step comes from [the earlier proof by Codex for ElonSG](https://github.com/ElonSG/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/blob/aad7ed914843abd54c3d0c98db93a94b3f5b82c4/docs/research/dyadic-kempner-neighbors/DyadicKempner.lean), reproduced here unchanged under CC BY 4.0. The case $D=2$ was already treated by [wanghuan-520](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2#issuecomment-8249958681) and the [one-sided inequality by jason-aelf](https://github.com/lean4human/L4H-20261230-023031-4330-ConsecutivePositiveIntegersHaveDistinctKempnerValues/issues/2#issuecomment-8253071708) covers some further pairs. The prime odd part allows the reduction to $p^D+1$ even when $u$ is arbitrarily large. Codex GPT-6 derived and checked the new criterion and its two corollaries. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
