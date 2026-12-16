module
public import Mathlib

@[expose] public section
/-!
# Exact disturbance thresholds for the plastic substitution

The comparison window bounds the real displacement of a competitor
from a reference. The complex error is measured relative to that reference.
An error may enter at each tick in any direction. All inequalities at
the decoding boundary are explicit. No probability law is used.
-/
noncomputable section
namespace PDT
/-- Evaluate an integer triple in the power basis. -/
def embed {K : Type*} [CommRing K] (t : K) (p : ℤ × ℤ × ℤ) : K :=
  (p.1 : K) + (p.2.1 : K) * t + (p.2.2 : K) * t ^ 2

end PDT

namespace PDT
namespace Padovan

/-- The three-letter alphabet of the Padovan substitution. -/
inductive Letter : Type
  | a | b | c
deriving DecidableEq

open Letter

/-- The Padovan substitution `s : a ↦ b, b ↦ c, c ↦ ab`. The letter `a` is
produced only inside the block `s c = ab`, immediately followed by `b`;
no block ends in `a`. -/
def s : Letter → List Letter
  | a => [b]
  | b => [c]
  | c => [a, b]

/-- `S` applies the substitution letterwise to a word (concatenating the
image blocks). -/
def S : List Letter → List Letter
  | [] => []
  | x :: w => s x ++ S w

end Padovan
end PDT

namespace PDT.PadovanClock


open PDT.Padovan PDT.Padovan.Letter

section Weights

variable {R : Type*} [CommSemiring R]

/-- Normalized inflation weight assigned to each letter. -/
def power (r : R) : Letter → R
  | a => 1
  | b => r
  | c => r^2

/-- Additive endpoint value of a finite word. -/
def wordValue (r : R) (w : List Letter) : R := (w.map (power r)).sum

end Weights
end PDT.PadovanClock

namespace PDT.PadovanStream
open PDT.Padovan PDT.Padovan.Letter
/-- The stages use every third substitution and form a nested sequence. -/
def U (n : ℕ) : List Letter := S^[3*n] [a]

end PDT.PadovanStream

open PDT PDT.Padovan PDT.PadovanClock PDT.PadovanStream
namespace PlasticGap
abbrev Label := ℤ × ℤ × ℤ


/-- Error after subtracting the noiseless reference trajectory. -/
def Driven (z : ℂ) (ε : ℝ) (w : ℕ → ℂ) : Prop :=
  ∀ n, ‖w (n+1) - z * w n‖ ≤ ε

/-- Compare to every nonzero displacement within the real window.
A tie fails the test. -/
def Correct (r : ℝ) (z : ℂ) (H : ℝ) (x : ℂ) : Prop :=
  ∀ p : Label, p ≠ 0 → |embed r p| ≤ H → ‖x‖ < ‖x - embed z p‖

def reach (z : ℂ) (ε : ℝ) (N : ℕ) : ℝ :=
  ε * ∑ i ∈ Finset.range N, ‖z‖^i

/-- One error vector is tested at either end of any eligible pair of
prefixes. Prefixes can occur at different stages since the stages nest. -/
def PrefixCorrect (r : ℝ) (z : ℂ) (H : ℝ) (x : ℂ) : Prop :=
  ∀ (j : ℕ) (u v : List Letter), u <+: U j → v <+: U j →
    wordValue r u ≠ wordValue r v → |wordValue r v - wordValue r u| ≤ H →
    ‖x‖ < ‖x - (wordValue z v - wordValue z u)‖

end PlasticGap
open PlasticGap

namespace PadovanStability

/-- The parameters exist, the contraction is exact, and integer levels cover all positive widths. -/
theorem scales :
    (∃ (r : ℝ) (z : ℂ), r^3 = r+1 ∧ z^3 = z+1 ∧ z.im ≠ 0) ∧
    ∀ (r : ℝ) (z : ℂ), r^3 = r+1 → z^3 = z+1 → z.im ≠ 0 →
      1 < r ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ ‖z‖ = r ^ (-(1/2) : ℝ) ∧
      ∀ H : ℝ, 0 < H → ∃ k : ℤ, r^k ≤ H ∧ H < r^(k+1) := by
  sorry

/-- The shortest transverse displacements are exactly the two signed powers.
The real displacement cutoff is closed. -/
theorem nearest (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (hi : z.im ≠ 0)
    (H : ℝ) (k : ℤ) (lo : r^k ≤ H) (up : H < r^(k+1)) :
    IsLeast {d : ℝ | ∃ p : Label, p ≠ 0 ∧ |embed r p| ≤ H ∧ ‖embed z p‖ = d} (‖z‖^k) ∧
    {x : ℂ | ∃ p : Label, p ≠ 0 ∧ |embed r p| ≤ H ∧ embed z p = x ∧ ‖x‖ = ‖z‖^k}
      = {z^k, -(z^k)} := by
  sorry

/-- Exact start, every tick through N. Equality at the threshold permits a tie. -/
theorem finite_horizon (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (hi : z.im ≠ 0)
    (H : ℝ) (k : ℤ) (lo : r^k ≤ H) (up : H < r^(k+1)) (ε : ℝ) (he : 0 ≤ ε) (N : ℕ) :
    (∀ w : ℕ → ℂ, w 0 = 0 → Driven z ε w → ∀ n ≤ N, Correct r z H (w n)) ↔
    reach z ε N < ‖z‖^k/2 := by
  sorry

/-- Every start in the open certification disk. Equality in the per-tick limit is safe.
Strictly above it, some disturbance beats the reference even from zero. -/
theorem infinite_horizon (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (hi : z.im ≠ 0)
    (H : ℝ) (k : ℤ) (lo : r^k ≤ H) (up : H < r^(k+1)) (ε : ℝ) (he : 0 ≤ ε) :
    ((∀ w : ℕ → ℂ, ‖w 0‖ < ‖z‖^k/2 → Driven z ε w → ∀ n, Correct r z H (w n)) ↔
      ε ≤ (1-‖z‖)*(‖z‖^k/2)) ∧
    ((1-‖z‖)*(‖z‖^k/2) < ε →
      ∃ (w : ℕ → ℂ) (N : ℕ) (p : Label), w 0 = 0 ∧ Driven z ε w ∧ p ≠ 0 ∧
        |embed r p| ≤ H ∧ embed z p = z^k ∧ ‖w N - embed z p‖ < ‖w N‖) := by
  sorry

/-- Every nonnegative power occurs as a difference between two prefixes
already by stage floor(k/3)+2. The same pair persists in every later stage. -/
theorem prefix_attainment (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (k : ℕ) :
    ∃ u v : List Letter, (∀ j ≥ k/3+2, u <+: U j ∧ v <+: U j) ∧
      wordValue r v - wordValue r u = r^k ∧ wordValue z v - wordValue z u = z^k := by
  sorry

/-- Restrict the competitors to actual Padovan prefix pairs. The two
sharp thresholds persist for all widths at least one. -/
theorem prefix_thresholds (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (hi : z.im ≠ 0)
    (H : ℝ) (k : ℕ) (lo : r^k ≤ H) (up : H < r^(k+1)) (ε : ℝ) (he : 0 ≤ ε) :
    (∀ N : ℕ, (∀ w : ℕ → ℂ, w 0 = 0 → Driven z ε w → ∀ n ≤ N, PrefixCorrect r z H (w n)) ↔
      reach z ε N < ‖z‖^k/2) ∧
    ((∀ w : ℕ → ℂ, ‖w 0‖ < ‖z‖^k/2 → Driven z ε w → ∀ n, PrefixCorrect r z H (w n)) ↔
      ε ≤ (1-‖z‖)*(‖z‖^k/2)) ∧
    ((1-‖z‖)*(‖z‖^k/2) < ε →
      ∃ (w : ℕ → ℂ) (N : ℕ) (u v : List Letter), w 0 = 0 ∧ Driven z ε w ∧
        (∀ j ≥ k/3+2, u <+: U j ∧ v <+: U j) ∧ wordValue r v - wordValue r u = r^k ∧
        wordValue z v - wordValue z u = z^k ∧
        ‖w N - (wordValue z v - wordValue z u)‖ < ‖w N‖) := by
  sorry

end PadovanStability
