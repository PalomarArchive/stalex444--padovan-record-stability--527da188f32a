module
public import Padovan.Cubic
@[expose] public section
-- Through the product bound in PdtCommitment.lean, Chiral Padovan Histories (MIT).

open Polynomial

namespace PDT

noncomputable section

def embed {K : Type*} [CommRing K] (t : K) (p : ℤ × ℤ × ℤ) : K :=
  (p.1 : K) + (p.2.1 : K) * t + (p.2.2 : K) * t ^ 2

def tick (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.2, p.1 + p.2.2, p.2.1)

def normForm (p : ℤ × ℤ × ℤ) : ℤ :=
  p.1 ^ 3 + p.2.1 ^ 3 + p.2.2 ^ 3 + 2 * p.1 ^ 2 * p.2.2 + p.1 * p.2.2 ^ 2
    - p.1 * p.2.1 ^ 2 - p.2.1 * p.2.2 ^ 2 - 3 * p.1 * p.2.1 * p.2.2

lemma embed_tick {K : Type*} [CommRing K] (t : K) (ht : t ^ 3 = t + 1)
    (p : ℤ × ℤ × ℤ) : embed t (tick p) = t * embed t p := by
  obtain ⟨a, b, c⟩ := p
  simp only [embed, tick]
  push_cast
  linear_combination (-(c : K)) * ht

lemma embed_tick_iter {K : Type*} [CommRing K] (t : K) (ht : t ^ 3 = t + 1)
    (p : ℤ × ℤ × ℤ) (n : ℕ) : embed t (tick^[n] p) = t ^ n * embed t p := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', embed_tick t ht, ih, pow_succ]
      ring

lemma embed_sub {K : Type*} [CommRing K] (t : K) (p q : ℤ × ℤ × ℤ) :
    embed t (p - q) = embed t p - embed t q := by
  simp only [embed, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

lemma conj_embed (z : ℂ) (p : ℤ × ℤ × ℤ) :
    (starRingEnd ℂ) (embed z p) = embed ((starRingEnd ℂ) z) p := by
  simp only [embed, map_add, map_mul, map_pow, map_intCast]

section RootPair

variable {r : ℝ} {z : ℂ}

private lemma z_ne_ofReal (him : z.im ≠ 0) : z ≠ (r : ℂ) := by
  intro h
  apply him
  rw [h, Complex.ofReal_im]

lemma quad_of_nonreal_root (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) : z ^ 2 + (r : ℂ) * z + ((r : ℂ) ^ 2 - 1) = 0 := by
  have hrC : (r : ℂ) ^ 3 = (r : ℂ) + 1 := by exact_mod_cast hr
  have hfac : (z - (r : ℂ)) * (z ^ 2 + (r : ℂ) * z + ((r : ℂ) ^ 2 - 1)) = 0 := by
    linear_combination hz - hrC
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) (z_ne_ofReal him)
  · exact h

lemma add_conj_root (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) : z + (starRingEnd ℂ) z = -(r : ℂ) := by
  have key := quad_of_nonreal_root hr hz him
  have key2 : ((starRingEnd ℂ) z) ^ 2 + (r : ℂ) * ((starRingEnd ℂ) z)
      + ((r : ℂ) ^ 2 - 1) = 0 := by
    have h := congrArg (starRingEnd ℂ) key
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero,
      Complex.conj_ofReal] at h
    exact h
  have hne : z - (starRingEnd ℂ) z ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact him (Complex.conj_eq_iff_im.mp h.symm)
  have hfac : (z - (starRingEnd ℂ) z) * (z + (starRingEnd ℂ) z + (r : ℂ)) = 0 := by
    linear_combination key - key2
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd h hne
  · linear_combination h

lemma mul_conj_root (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) : z * (starRingEnd ℂ) z = (r : ℂ) ^ 2 - 1 := by
  have key := quad_of_nonreal_root hr hz him
  have hsum := add_conj_root hr hz him
  linear_combination z * hsum - key

theorem tick_contraction (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) : r * ‖z‖ ^ 2 = 1 := by
  have h := mul_conj_root hr hz him
  rw [Complex.mul_conj] at h
  have h2 : Complex.normSq z = r ^ 2 - 1 := by exact_mod_cast h
  rw [← Complex.normSq_eq_norm_sq, h2]
  linear_combination hr

theorem one_lt_root (hr : r ^ 3 = r + 1) : 1 < r := by
  by_contra hle
  rw [not_lt] at hle
  have h1 : 0 ≤ (1 - r) * (r + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : (1 - r) * (r + 1) ^ 2 = -r ^ 2 := by linear_combination -hr
  have h3 : r ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg r)
  have h4 : r = 0 := sq_eq_zero_iff.mp h3
  rw [h4] at hr
  norm_num at hr

theorem norm_z_lt_one (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) : ‖z‖ < 1 := by
  have h1 := tick_contraction hr hz him
  have h2 := one_lt_root hr
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ + 1)]

theorem norm_z_eq_rpow (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) : ‖z‖ = r ^ (-(1 / 2) : ℝ) := by
  have h1 := tick_contraction hr hz him
  have hrpos : (0 : ℝ) < r := lt_trans one_pos (one_lt_root hr)
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hz2 : ‖z‖ ^ 2 = r⁻¹ := by
    field_simp
    linear_combination h1
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ = Real.sqrt r⁻¹ := by rw [hz2]
    _ = (r⁻¹) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    _ = (r ^ ((-1 : ℝ))) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_neg_one]
    _ = r ^ ((-1 : ℝ) * (1 / 2)) := (Real.rpow_mul hrpos.le _ _).symm
    _ = r ^ (-(1 / 2) : ℝ) := by norm_num

lemma normForm_factor (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) (p : ℤ × ℤ × ℤ) :
    ((embed r p : ℝ) : ℂ) * embed z p * (starRingEnd ℂ) (embed z p)
      = ((normForm p : ℤ) : ℂ) := by
  obtain ⟨a, b, c⟩ := p
  have hrC : (r : ℂ) ^ 3 = (r : ℂ) + 1 := by exact_mod_cast hr
  have key := quad_of_nonreal_root hr hz him
  have hconj : (starRingEnd ℂ) z = -(r : ℂ) - z := by
    linear_combination add_conj_root hr hz him
  rw [conj_embed]
  simp only [embed, normForm]
  rw [hconj]
  push_cast
  linear_combination
    (2 * (a : ℂ) ^ 2 * c - a * (b : ℂ) ^ 2 + 3 * (a : ℂ) * b * c * r
      + (a : ℂ) * c ^ 2 * (r : ℂ) ^ 2 + (a : ℂ) * c ^ 2 * r * z
      + (a : ℂ) * c ^ 2 * z ^ 2 + (a : ℂ) * c ^ 2 - (b : ℂ) ^ 3 * r
      + (b : ℂ) * c ^ 2 * (r : ℂ) ^ 2 * z + (b : ℂ) * c ^ 2 * r * z ^ 2
      + (b : ℂ) * c ^ 2 * r - (c : ℂ) ^ 3 * (r : ℂ) ^ 4
      + (c : ℂ) ^ 3 * (r : ℂ) ^ 3 * z + (c : ℂ) ^ 3 * (r : ℂ) ^ 2 * z ^ 2
      + (c : ℂ) ^ 3 * (r : ℂ) ^ 2) * key
    + (-3 * (a : ℂ) * b * c + (b : ℂ) ^ 3 - (b : ℂ) * c ^ 2
      + (c : ℂ) ^ 3 * (r : ℂ) ^ 3 - (c : ℂ) ^ 3 * r + (c : ℂ) ^ 3) * hrC

lemma normForm_eq_mul_normSq (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) (p : ℤ × ℤ × ℤ) :
    (normForm p : ℝ) = embed r p * Complex.normSq (embed z p) := by
  have h := normForm_factor hr hz him p
  rw [mul_assoc, Complex.mul_conj] at h
  exact_mod_cast h.symm

lemma embed_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {t : K}
    (ht : t ^ 3 = t + 1) {p : ℤ × ℤ × ℤ} (hp : p ≠ 0) : embed t p ≠ 0 := by
  obtain ⟨a, b, c⟩ := p
  have htroot : aeval t (X ^ 3 - X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    linear_combination ht
  have hmonic : (X ^ 3 - X - 1 : ℚ[X]).Monic := by monicity!
  have hmin : minpoly ℚ t = X ^ 3 - X - 1 :=
    (minpoly.eq_of_irreducible_of_monic cubicQ_irreducible htroot hmonic).symm
  intro h0
  have hqz : aeval t (C (a : ℚ) + C (b : ℚ) * X + C (c : ℚ) * X ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow, aeval_X, map_intCast]
    simpa [embed] using h0
  have hqne : (C (a : ℚ) + C (b : ℚ) * X + C (c : ℚ) * X ^ 2) ≠ 0 := by
    intro hq0
    apply hp
    have ha' : a = 0 := by
      have h := congrArg (fun f => Polynomial.coeff f 0) hq0
      simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_zero] at h
      norm_num at h
      exact h
    have hb' : b = 0 := by
      have h := congrArg (fun f => Polynomial.coeff f 1) hq0
      simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_zero] at h
      norm_num at h
      exact h
    have hc' : c = 0 := by
      have h := congrArg (fun f => Polynomial.coeff f 2) hq0
      simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, coeff_zero] at h
      norm_num at h
      exact h
    subst ha' hb' hc'
    rfl
  have hle := minpoly.degree_le_of_ne_zero ℚ t hqne hqz
  have h1 : (minpoly ℚ t).natDegree ≤
      (C (a : ℚ) + C (b : ℚ) * X + C (c : ℚ) * X ^ 2).natDegree :=
    Polynomial.natDegree_le_natDegree hle
  have h2 : (minpoly ℚ t).natDegree = 3 := by
    rw [hmin]
    compute_degree!
  have h3 : (C (a : ℚ) + C (b : ℚ) * X + C (c : ℚ) * X ^ 2).natDegree ≤ 2 := by
    compute_degree!
  omega

theorem meyer_separation (hr : r ^ 3 = r + 1) (hz : z ^ 3 = z + 1)
    (him : z.im ≠ 0) (p : ℤ × ℤ × ℤ) (hp : p ≠ 0) :
    1 ≤ |embed r p| * ‖embed z p‖ ^ 2 := by
  have hfac := normForm_eq_mul_normSq hr hz him p
  have h1 : embed r p ≠ 0 := embed_ne_zero (by exact_mod_cast hr) hp
  have h2 : embed z p ≠ 0 := embed_ne_zero hz hp
  have hNne : normForm p ≠ 0 := by
    intro h
    apply mul_ne_zero h1 (fun hh => h2 (Complex.normSq_eq_zero.mp hh))
    rw [← hfac, h, Int.cast_zero]
  have hN1 : (1 : ℤ) ≤ |normForm p| := Int.one_le_abs hNne
  calc (1 : ℝ) ≤ |(normForm p : ℝ)| := by exact_mod_cast hN1
    _ = |embed r p * Complex.normSq (embed z p)| := by rw [hfac]
    _ = |embed r p| * Complex.normSq (embed z p) := by
        rw [abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
    _ = |embed r p| * ‖embed z p‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]

end RootPair
end
end PDT
