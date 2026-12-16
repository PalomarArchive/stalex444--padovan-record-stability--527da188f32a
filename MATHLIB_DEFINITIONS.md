# Definition guide

The public [Challenge](Challenge.lean) imports only Mathlib. The [Solution](Solution.lean) reaches the matching definitions through public imports. Neither side imports the other.

| Object | Formal meaning |
|---|---|
| `Label` and `PDT.embed` | An integer triple evaluated in the power basis. The same coefficients are used at the real and complex roots. No quotient or rounding is applied. |
| `Correct` | Quantifies over every nonzero difference triple within a closed bound on absolute real displacement. A complex distance tie fails. |
| `Driven` | The additive input is reconstructed as the difference between the next sample and multiplication by the complex root. There is no independence or mean-zero condition. |
| `reach` | The error bound times a finite sum over `Finset.range N`, with exponents from zero to N−1. |
| `S` and `U` | List substitution and its 3j-fold iterate starting from the one-letter word a. `U_prefix_mono` proves nesting. |
| `wordValue` | Sum of the weights 1, t and t². This is an additive prefix coordinate. |
| `PrefixCorrect` | Every ordered pair of prefixes of each common stage, with distinct real readings and eligible real displacement. The error is relative to the first reading. |
| `IsLeast` | A lower bound attained by a member of the displayed set. The second conjunct in `nearest` classifies all complex displacements attaining it. |

The two horizons have different initial conditions. At a finite horizon the start is exactly zero. The perpetual statement quantifies over all starts strictly inside the half-gap disk and all natural ticks.

Lean uses real absolute value for the real embedding and the usual complex norm for the transverse embedding. In statements 1–4 scale exponents are integers, so negative powers use inversion. The common norm factor is positive by `scales`. Prefix exponents are natural numbers. The [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) supplies the standard notions of order, complex numbers, powers, real limits and list prefixes. The integer norm computation and the conversion from words to integer triples are proved locally.
