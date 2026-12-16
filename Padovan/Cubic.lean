module
public import Mathlib
@[expose] public section
-- Cubic part of PdtIrreducible.lean from Chiral Padovan Histories, MIT.

namespace PDT

open Polynomial

/-- The cubic x³ - x - 1 over ℤ. -/
noncomputable def cubicZ : ℤ[X] := X ^ 3 - X - 1

lemma cubicZ_monic : (cubicZ).Monic := by
  unfold cubicZ
  monicity!

/-- The image of cubicZ under ℤ → ZMod 2. -/
lemma cubicZ_map2 : cubicZ.map (Int.castRingHom (ZMod 2)) = X ^ 3 + X + 1 := by
  unfold cubicZ
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have e : (2 : ZMod 2) = 0 := by decide
    calc (2 : (ZMod 2)[X]) = C (2 : ZMod 2) := (C_ofNat 2).symm
      _ = C (0 : ZMod 2) := by rw [e]
      _ = 0 := by simp
  linear_combination (-(X : (ZMod 2)[X]) - 1) * h2

/-- x³ + x + 1 is irreducible over 𝔽₂ (it has no root in 𝔽₂). -/
lemma cubic_irred_zmod2 : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · -- natDegree ∈ [1,3]
    have hd : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    rw [Finset.mem_Icc, hd]
    omega
  · -- no root
    intro x
    rw [IsRoot.def]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- x³ - x - 1 is irreducible over ℤ. -/
lemma cubicZ_irred : Irreducible cubicZ := by
  apply cubicZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
  rw [cubicZ_map2]
  exact cubic_irred_zmod2

/-- x³ - x - 1 is irreducible over ℚ. -/
theorem cubicQ_irreducible :
    Irreducible (X ^ 3 - X - 1 : ℚ[X]) := by
  have h := (cubicZ_monic.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mp cubicZ_irred
  have hmap : cubicZ.map (algebraMap ℤ ℚ) = (X ^ 3 - X - 1 : ℚ[X]) := by
    unfold cubicZ
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rwa [hmap] at h

end PDT
