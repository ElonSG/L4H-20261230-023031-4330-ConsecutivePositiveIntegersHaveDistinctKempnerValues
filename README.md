# Can consecutive positive integers have the same Kempner value?

## Original statement

For $k\ge 1$, let $S(k)$ be the least positive integer $m$ such that $k\mid m!$. Is $S(k+1)\ne S(k)$ for every positive integer $k$?

## Source or original work

Florentin Smarandache published problem 2068 in 1990. I. Prodanescu and L. Tutescu date his proposal to 1986. T. D. Noe records the case under Tutescu’s name. We follow the positive minimum in A002034. The definition by @bear20252026 in Open Math Agents allows zero.

## Definitions and assumptions

Inputs are positive integers and $S(1)=1$. There is no upper limit on the starting index.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Coincidences of the Kempner function at fixed gaps

https://raw.githubusercontent.com/oeis/oeisdata/847798eafedfc5f486a00619e2926cfdb6bf73f9/seq/A099/A099118.seq

Paper 6b289c7c6794c3ebf53193db / 7 / root

SHA-256: cd62a4e2a0d2ea92f669adf1de1fb210a57bdae6db007bc4036e6c0eff8655be

OEIS A099118, revision 10, lines 2 to 4, first term and named conjecture

%S A099118 0,1,2,2,3,0,9,3,2,5,18,2,28,9,2,1,53,2,79,5,10,23
%N A099118 Conjectured number of times that S(k+n) = S(k), where S is the Kempner function A002034.
%C A099118 Numbers k up to 10^8 have been tested. Tutescu's conjecture is the case n=1.
