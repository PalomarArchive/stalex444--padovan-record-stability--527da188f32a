module
public import Padovan.Gap
@[expose] public section

open PDT Filter Topology
noncomputable section
namespace PlasticGap

/-- Error after subtracting the noiseless reference trajectory. -/
def Driven (z : ℂ) (ε : ℝ) (w : ℕ → ℂ) : Prop :=
  ∀ n, ‖w (n+1) - z * w n‖ ≤ ε

/-- Compare to every nonzero displacement within the real window.
A tie fails the test. -/
def Correct (r : ℝ) (z : ℂ) (H : ℝ) (x : ℂ) : Prop :=
  ∀ p : Label, p ≠ 0 → |embed r p| ≤ H → ‖x‖ < ‖x - embed z p‖

def reach (z : ℂ) (ε : ℝ) (N : ℕ) : ℝ :=
  ε * ∑ i ∈ Finset.range N, ‖z‖^i

variable {r ε H : ℝ} {z : ℂ} {k : ℤ}

theorem rec_reach (z : ℂ) (ε : ℝ) (n : ℕ) :
    reach z ε (n+1) = ‖z‖ * reach z ε n + ε := by
  unfold reach
  rw [geom_sum_succ]
  ring

theorem reach_mono (z : ℂ) (he : 0 ≤ ε) : Monotone (reach z ε) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold reach
  rw [Finset.sum_range_succ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) he

theorem from_zero {w : ℕ → ℂ} (hw : w 0 = 0) (hd : Driven z ε w) (n : ℕ) :
    ‖w n‖ ≤ reach z ε n := by
  induction n with
  | zero => simp [hw,reach]
  | succ n ih =>
    have h := norm_add_le (z * w n) (w (n+1) - z * w n)
    rw [add_sub_cancel,norm_mul] at h
    rw [rec_reach]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg z)) (hd n))

/-- Choose the phases in advance so that the maximal radius is reached
toward z^k at the specified tick. Negative powers are allowed. -/
theorem steer (h : z ≠ 0) (he : 0 ≤ ε) (k : ℤ) (N : ℕ) :
    ∃ w : ℕ → ℂ, w 0 = 0 ∧ Driven z ε w ∧
      ‖w N‖ = reach z ε N ∧ ‖w N - z^k‖ = |reach z ε N - ‖z‖^k| := by
  let a := ‖z‖
  have ha : 0 < a := norm_pos_iff.mpr h
  let u := z / (a : ℂ)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact div_self ha.ne'
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hzu : z = (a:ℂ) * u := (mul_div_cancel₀ z (by exact_mod_cast ha.ne' : (a:ℂ) ≠ 0)).symm
  let b := (u^N)⁻¹ * u^k
  have hbn : ‖b‖ = 1 := by simp [b,norm_pow,norm_zpow,hu]
  let w (n : ℕ) := (reach z ε n : ℂ) * (u^n * b)
  have e : w N = (reach z ε N : ℂ) * u^k := by simp [w,b,← mul_assoc,hu0]
  have pos : 0 ≤ reach z ε N := mul_nonneg he (Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) _)
  refine ⟨w,by simp [w,reach],?_,?_,?_⟩
  · intro n
    have ht : w (n+1) - z * w n = (ε:ℂ) * (u^(n+1) * b) := by
      unfold w
      rw [rec_reach,Complex.ofReal_add,Complex.ofReal_mul,pow_succ]
      conv_lhs => rhs; lhs; rw [hzu]
      unfold a
      ring
    rw [ht,norm_mul,norm_mul,norm_pow,hu,hbn,Complex.norm_real,Real.norm_of_nonneg he]
    simp
  · rw [e,norm_mul,norm_zpow,hu,one_zpow,mul_one,Complex.norm_real,Real.norm_of_nonneg pos]
  · have eq : z^k = ((‖z‖^k : ℝ) : ℂ) * u^k := by
      rw [Complex.ofReal_zpow,← mul_zpow]
      exact congrArg (fun v : ℂ => v^k) hzu
    rw [e,eq,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_zpow,hu,one_zpow,mul_one,
      Complex.norm_real,Real.norm_eq_abs]

theorem read_ball (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (hhi : H < r^(k+1)) {x : ℂ} (hx : ‖x‖ < ‖z‖^k / 2) : Correct r z H x := by
  intro p hp hw
  have g := gap hr hz him k p hp (hw.trans_lt hhi)
  have h := norm_sub_le x (x - embed z p)
  rw [sub_sub_cancel] at h
  linarith

theorem finite_window (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (hlo : r^k ≤ H) (hhi : H < r^(k+1)) (he : 0 ≤ ε) (N : ℕ) :
    (∀ w : ℕ → ℂ, w 0 = 0 → Driven z ε w → ∀ n ≤ N, Correct r z H (w n)) ↔
      reach z ε N < ‖z‖^k / 2 := by
  constructor
  · intro h
    obtain ⟨p,hp,hx,hy⟩ := unit_point hr hz him k
    obtain ⟨w,hw,hd,ha,hb⟩ := steer (zn him) he k N
    have pos : 0 < r := lt_trans one_pos (one_lt_root hr)
    have t := h w hw hd N le_rfl p hp (by rw [hx,abs_of_pos (by positivity)]; exact hlo)
    rw [hy,ha,hb] at t
    have : 0 < ‖z‖^k := zpow_pos (norm_pos_iff.mpr (zn him)) _
    rcases lt_abs.mp t with hl|hl <;> linarith
  · intro h w hw hd n hn
    exact read_ball hr hz him hhi (((from_zero hw hd n).trans (reach_mono z he hn)).trans_lt h)

theorem unlimited (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (hhi : H < r^(k+1)) (he : ε ≤ (1 - ‖z‖) * (‖z‖^k/2))
    (w : ℕ → ℂ) (hw : ‖w 0‖ < ‖z‖^k/2) (hd : Driven z ε w) (n : ℕ) :
    Correct r z H (w n) := by
  apply read_ball hr hz him hhi
  induction n with
  | zero => exact hw
  | succ n ih =>
    have h := norm_add_le (z * w n) (w (n+1) - z * w n)
    rw [add_sub_cancel,norm_mul] at h
    linarith [hd n, mul_lt_mul_of_pos_left ih (norm_pos_iff.mpr (zn him))]

theorem eventually_cross (ha : ‖z‖ < 1) (he : (1-‖z‖) * (‖z‖^k/2) < ε) :
    ∃ N : ℕ, ‖z‖^k/2 < reach z ε N := by
  have gt : ‖z‖^k/2 < ε/(1-‖z‖) :=
    (lt_div_iff₀ (sub_pos.mpr ha)).mpr (by rw [mul_comm]; exact he)
  have tend : Tendsto (reach z ε) atTop (𝓝 (ε/(1-‖z‖))) := by
    have h := (hasSum_geometric_of_lt_one (norm_nonneg _) ha).tendsto_sum_nat
    rw [div_eq_mul_inv]
    exact h.const_mul ε
  exact (tend.eventually (lt_mem_nhds gt)).exists

theorem loss (hr : r^3 = r+1) (hz : z^3 = z+1) (him : z.im ≠ 0)
    (he : 0 ≤ ε) (hbad : (1-‖z‖) * (‖z‖^k/2) < ε) :
    ∃ (w : ℕ → ℂ) (N : ℕ), w 0 = 0 ∧ Driven z ε w ∧ ‖w N - z^k‖ < ‖w N‖ := by
  obtain ⟨N,hN⟩ := eventually_cross (norm_z_lt_one hr hz him) hbad
  obtain ⟨w,hw,hd,ha,hb⟩ := steer (zn him) he k N
  have hp : 0 < ‖z‖^k := zpow_pos (norm_pos_iff.mpr (zn him)) _
  exact ⟨w,N,hw,hd, by rw [ha,hb]; exact abs_lt.mpr ⟨by linarith,by linarith⟩⟩

end PlasticGap
