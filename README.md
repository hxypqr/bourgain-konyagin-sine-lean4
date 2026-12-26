# The Bourgain–Konyagin sine-sum problem

Lean 4 proofs of the lower bounds in Part I of [Xiyu Hu, *Power Improvements* (arXiv:2612.02554v3)](https://arxiv.org/abs/2612.02554v3). Only the sine-sum part is treated here.

For each nonempty set $A$ of $N$ distinct positive integers, write

$$
M(A)=\max_{0\le t\le1}\left|\sum_{a\in A}\sin(2\pi at)\right|,
\qquad D(A)=\sup_{u>0}|A\cap[u,2u]|,
\qquad L=\log(2N).
$$

The [main module](Sine/Main.lean) proves the two statements of the paper and a quantitative strengthening. With absolute positive constants, the discrete argument gives

$$
M(A)\sqrt{D(A)}\ge cN\exp(-C\sqrt{L}\log(2+L)),
$$

$$
M_{\sin}(N)=\inf_{|A|=N}M(A)\ge c'N^{2/3}\exp(-C'\sqrt{L}\log(2+L)).
$$

The exponent of $\log(2+L)$ inside the loss is $1$ here and $3/2$ in the v3 statements. The loss is still subpolynomial. This project does not assert a constant-times-$N^{2/3}$ lower bound.

## Where to start

All names below lie in the `Sine` namespace.

| Statement | Lean declaration |
| --- | --- |
| Theorem I.1.1 with the published preprint loss | `theorem_I_1_1` |
| Theorem I.1.2 with the same loss | `theorem_I_1_2` |
| Strengthened minimax and dyadic bounds | `minimax_sharp_loss`, `tradeoff_sharp_loss` |
| Every fixed positive exponent loss | `epsilon_bound` |
| A maximizing phase for each frequency set | `exists_phase` |
| Equivalence of the dyadic definitions and attainment | [`dyadic_eq`, `attained`](Sine/Extrema.lean) |

The [proof guide](PROOF_GUIDE.md) explains how binary noise, a squared Fejér polynomial and a finite Fourier probe replace several analytic steps of the paper. [Audit.lean](Audit.lean) states the two original bounds using mathlib definitions and also checks the strengthened phase statement. The final theorems have no additional mathematical hypotheses.

## Verification

Lean and mathlib are pinned to v4.32.1. From the repository root, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

In PowerShell, `./Verify.ps1 -FetchCache -Replay` performs the same checks. The audit rejects project axioms and any dependency outside the standard `propext`, `Classical.choice`, and `Quot.sound`. The replay imports mathlib afresh and checks logical declarations again. It skips two compiler-generated recursion helpers for the polynomial recurrence. See [Verification.txt](Verification.txt) for the local result.

## Credits

The paper is by Xiyu Hu. AI assistance was used extensively in developing the discrete argument, writing the Lean proofs and preparing the documentation.
