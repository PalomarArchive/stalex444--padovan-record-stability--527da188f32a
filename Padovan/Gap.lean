module
public import Padovan.Norm

@[expose] public section
open PDT
noncomputable section
namespace PlasticGap
abbrev Label := ℤ × ℤ × ℤ
variable {r : ℝ} {z : ℂ}

theorem small (hr : r^3 = r+1) : r < 3/2 := by
  by_contra! h
  have h' := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ r^2 + (3/2)*r + (3/2)^2 - 1 by nlinarith)
  nlinarith

theorem zn (him : z.im ≠ 0) : z ≠ 0 := by intro e; simp [e] at him

theorem rescale (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (p : Label) (k : ℤ) :
    ∃ q : Label, embed r q = r^k * embed r p ∧ embed z q = z^k * embed z p := by
  have rn : r ≠ 0 := (one_lt_root hr).trans' one_pos |>.ne'
  induction k using Int.induction_on with
  | zero => exact ⟨p,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨q,h₁,h₂⟩ := ih
    exact ⟨tick q, by rw [embed_tick r hr,h₁,zpow_add₀ rn,zpow_one]; ring,
        by rw [embed_tick z hz,h₂,zpow_add₀ (zn him),zpow_one]; ring⟩
  | pred i ih =>
    obtain ⟨⟨a,b,c⟩,h₁,h₂⟩ := ih
    let q : Label := (b-a,c,a)
    have e : tick q = (a,b,c) := by simp [q,tick]
    refine ⟨q,?_,?_⟩
    · apply mul_left_cancel₀ rn
      rw [← embed_tick r hr,e,h₁,zpow_sub₀ rn,zpow_one]
      field_simp
    · apply mul_left_cancel₀ (zn him)
      rw [← embed_tick z hz,e,h₂,zpow_sub₀ (zn him),zpow_one]
      field_simp [zn him]

theorem unit_point (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0) (k : ℤ) :
    ∃ q : Label, q ≠ 0 ∧ embed r q = r^k ∧ embed z q = z^k := by
  obtain ⟨q,h,g⟩ := rescale hr hz him (1,0,0) k
  simp [embed] at h g
  have rp : 0 < r := lt_trans one_pos (one_lt_root hr)
  refine ⟨q,?_,by simpa [embed] using h,by simpa [embed] using g⟩
  rintro rfl
  have hp : 0 < r^k := by positivity
  simp at h
  linarith

/-- Two different labels of transverse modulus at most one cannot be
closer in the real embedding than one quarter. -/
theorem apart (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    {p q : Label} (h : embed r p ≠ embed r q)
    (hp : ‖embed z p‖ ≤ 1) (hq : ‖embed z q‖ ≤ 1) :
    1/4 ≤ |embed r p - embed r q| := by
  have hne : p ≠ q := fun e => h (congrArg _ e)
  have b := meyer_separation hr hz him (p-q) (sub_ne_zero.mpr hne)
  rw [embed_sub,embed_sub] at b
  have hu : ‖embed z p - embed z q‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hsq : ‖embed z p - embed z q‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (embed z p - embed z q)]
  linarith [b.trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))]

theorem positive_base (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (p : Label) (hp : 0 < embed r p) (hu : embed r p < r) (hs : ‖embed z p‖ ≤ 1) :
    embed r p = 1 ∧ embed z p = 1 := by
  have hne : p ≠ 0 := by intro e; simp [e,embed] at hp
  have b := meyer_separation hr hz him p hne
  rw [abs_of_pos hp] at b
  have hlow : 1 ≤ embed r p := by
    have t : ‖embed z p‖^2 ≤ 1 := by nlinarith [norm_nonneg (embed z p)]
    nlinarith
  have e : embed r p = 1 := by
    by_contra h
    have lo := apart hr hz him (p := p) (q := (1,0,0)) (by simpa [embed] using h)
      hs (by simp [embed])
    have hi := apart hr hz him (p := (0,1,0)) (q := p) (by simpa [embed] using hu.ne')
      (by simpa [embed] using (norm_z_lt_one hr hz him).le) hs
    have t : (1:ℝ)/4 ≤ |embed r p - 1| := by simpa [embed] using lo
    have v : (1:ℝ)/4 ≤ |r - embed r p| := by simpa [embed] using hi
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)] at t
    rw [abs_of_pos (sub_pos.mpr hu)] at v
    linarith [small hr]
  have ep : p = (1,0,0) := by
    by_contra hh
    have h := PDT.embed_ne_zero (t := r) (by exact_mod_cast hr) (sub_ne_zero.mpr hh)
    rw [embed_sub,e] at h
    simp [embed] at h
  exact ⟨e,by simp [ep,embed]⟩

theorem base (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (p : Label) (hp : embed r p ≠ 0) (hu : |embed r p| < r) (hs : ‖embed z p‖ ≤ 1) :
    (embed r p = 1 ∧ embed z p = 1) ∨ (embed r p = -1 ∧ embed z p = -1) := by
  rcases hp.lt_or_gt with hn|hn
  · have t : embed r (0-p) = -embed r p := by rw [embed_sub]; simp [embed]
    have u : embed z (0-p) = -embed z p := by rw [embed_sub]; simp [embed]
    rw [abs_of_neg hn] at hu
    have h := positive_base hr hz him (0-p) (by rw [t]; linarith) (by rwa [t])
      (by rwa [u,norm_neg])
    rw [t,u] at h
    exact Or.inr ⟨neg_eq_iff_eq_neg.mp h.1,neg_eq_iff_eq_neg.mp h.2⟩
  · rw [abs_of_pos hn] at hu
    exact Or.inl (positive_base hr hz him p hn hu hs)

theorem rigidity (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (k : ℤ) (p : Label) (hp : p ≠ 0) (hx : |embed r p| < r^(k+1))
    (hy : ‖embed z p‖ ≤ ‖z‖^k) :
    (embed r p = r^k ∧ embed z p = z^k) ∨ (embed r p = -r^k ∧ embed z p = -z^k) := by
  obtain ⟨q,eqr,eqz⟩ := rescale hr hz him p (-k)
  have rp : 0 < r := lt_trans one_pos (one_lt_root hr)
  have rk : 0 < r^k := by positivity
  have zk : z^k ≠ 0 := zpow_ne_zero _ (zn him)
  rw [zpow_neg,← div_eq_inv_mul] at eqr eqz
  have hn : embed r q ≠ 0 := by
    rw [eqr]; exact div_ne_zero (PDT.embed_ne_zero (by exact_mod_cast hr) hp) rk.ne'
  have h1 : |embed r q| < r := by
    rw [eqr,abs_div,abs_of_pos rk,div_lt_iff₀ rk]
    rwa [zpow_add₀ rp.ne',zpow_one,mul_comm] at hx
  have h2 : ‖embed z q‖ ≤ 1 := by
    rw [eqz,norm_div,div_le_one (norm_pos_iff.mpr zk),norm_zpow]
    exact hy
  have f := base hr hz him q hn h1 h2
  rw [eqr,eqz,div_eq_iff rk.ne',div_eq_iff zk,div_eq_iff rk.ne',div_eq_iff zk] at f
  simpa using f

theorem gap (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (k : ℤ) (p : Label) (hp : p ≠ 0) (hx : |embed r p| < r^(k+1)) :
    ‖z‖^k ≤ ‖embed z p‖ := by
  by_contra! hy
  rcases rigidity hr hz him k p hp hx hy.le with h|h <;>
    simp [h.2,norm_zpow] at hy

end PlasticGap
