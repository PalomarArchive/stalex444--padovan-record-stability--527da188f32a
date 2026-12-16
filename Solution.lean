module
public import Padovan.Roots
public import Padovan.Words

@[expose] public section
noncomputable section
open PDT PDT.Padovan PDT.PadovanClock PDT.PadovanStream PlasticGap
namespace PadovanStability

/-- The parameters exist, the contraction is exact, and integer levels cover all positive widths. -/
theorem scales :
    (∃ (r : ℝ) (z : ℂ), r^3 = r+1 ∧ z^3 = z+1 ∧ z.im ≠ 0) ∧
    ∀ (r : ℝ) (z : ℂ), r^3 = r+1 → z^3 = z+1 → z.im ≠ 0 →
      1 < r ∧ 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ ‖z‖ = r ^ (-(1/2) : ℝ) ∧
      ∀ H : ℝ, 0 < H → ∃ k : ℤ, r^k ≤ H ∧ H < r^(k+1) := by
  refine ⟨roots,?_⟩
  intro r z hr hz hi
  exact ⟨one_lt_root hr,norm_pos_iff.mpr (zn hi),norm_z_lt_one hr hz hi,
    norm_z_eq_rpow hr hz hi,fun _ h => exists_mem_Ico_zpow h (one_lt_root hr)⟩

/-- The shortest transverse displacements are exactly the two signed powers.
The real displacement cutoff is closed. -/
theorem nearest (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (hi : z.im ≠ 0)
    (H : ℝ) (k : ℤ) (lo : r^k ≤ H) (up : H < r^(k+1)) :
    IsLeast {d : ℝ | ∃ p : Label, p ≠ 0 ∧ |embed r p| ≤ H ∧ ‖embed z p‖ = d} (‖z‖^k) ∧
    {x : ℂ | ∃ p : Label, p ≠ 0 ∧ |embed r p| ≤ H ∧ embed z p = x ∧ ‖x‖ = ‖z‖^k}
      = {z^k, -(z^k)} := by
  obtain ⟨p,hp,hx,hy⟩ := unit_point hr hz hi k
  have pos := lt_trans one_pos (one_lt_root hr)
  have bound : |embed r p| ≤ H := by rw [hx,abs_of_pos (by positivity)]; exact lo
  refine ⟨⟨⟨p,hp,bound,by rw [hy,norm_zpow]⟩,?_⟩,?_⟩
  · rintro d ⟨q,hq,h,e⟩
    rw [← e]
    exact gap hr hz hi k q hq (h.trans_lt up)
  · ext x
    constructor
    · rintro ⟨q,hq,h,rfl,hmin⟩
      rcases rigidity hr hz hi k q hq (h.trans_lt up) hmin.le with g|g
      · exact Or.inl g.2
      · exact Or.inr g.2
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl)
      · exact ⟨p,hp,bound,hy,norm_zpow z k⟩
      · refine ⟨0-p,by simpa using hp,?_,?_,by rw [norm_neg,norm_zpow]⟩
        · rwa [embed_sub,show embed r 0 = 0 by simp [embed],zero_sub,abs_neg]
        · rw [embed_sub,hy]; simp [embed]

/-- Exact start, every tick through N. Equality at the threshold permits a tie. -/
theorem finite_horizon (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (hi : z.im ≠ 0)
    (H : ℝ) (k : ℤ) (lo : r^k ≤ H) (up : H < r^(k+1)) (ε : ℝ) (he : 0 ≤ ε) (N : ℕ) :
    (∀ w : ℕ → ℂ, w 0 = 0 → Driven z ε w → ∀ n ≤ N, Correct r z H (w n)) ↔
    reach z ε N < ‖z‖^k/2 := by
  exact finite_window hr hz hi lo up he N

/-- Every start in the open certification disk. Equality in the per-tick limit is safe.
Strictly above it, some disturbance beats the reference even from zero. -/
theorem infinite_horizon (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (hi : z.im ≠ 0)
    (H : ℝ) (k : ℤ) (lo : r^k ≤ H) (up : H < r^(k+1)) (ε : ℝ) (he : 0 ≤ ε) :
    ((∀ w : ℕ → ℂ, ‖w 0‖ < ‖z‖^k/2 → Driven z ε w → ∀ n, Correct r z H (w n)) ↔
      ε ≤ (1-‖z‖)*(‖z‖^k/2)) ∧
    ((1-‖z‖)*(‖z‖^k/2) < ε →
      ∃ (w : ℕ → ℂ) (N : ℕ) (p : Label), w 0 = 0 ∧ Driven z ε w ∧ p ≠ 0 ∧
        |embed r p| ≤ H ∧ embed z p = z^k ∧ ‖w N - embed z p‖ < ‖w N‖) := by
  have pos := lt_trans one_pos (one_lt_root hr)
  obtain ⟨p,hp,hx,hy⟩ := unit_point hr hz hi k
  have bound : |embed r p| ≤ H := by rw [hx,abs_of_pos (by positivity)]; exact lo
  refine ⟨⟨?_,fun h => unlimited hr hz hi up h⟩,?_⟩
  · intro h
    by_contra! hb
    obtain ⟨w,N,hw,hd,g⟩ := loss hr hz hi he hb
    have ha := norm_pos_iff.mpr (zn hi)
    have t := h w (by rw [hw,norm_zero]; positivity) hd N p hp bound
    rw [hy] at t
    exact t.not_ge g.le
  · intro hb
    obtain ⟨w,N,hw,hd,g⟩ := loss hr hz hi he hb
    exact ⟨w,N,p,hw,hd,hp,bound,hy,by rwa [hy]⟩

/-- Every nonnegative power occurs as a difference between two prefixes
already by stage floor(k/3)+2. The same pair persists in every later stage. -/
theorem prefix_attainment (r : ℝ) (z : ℂ) (hr : r^3 = r+1) (hz : z^3 = z+1) (k : ℕ) :
    ∃ u v : List Letter, (∀ j ≥ k/3+2, u <+: U j ∧ v <+: U j) ∧
      wordValue r v - wordValue r u = r^k ∧ wordValue z v - wordValue z u = z^k := by
  exact prefix_unit hr hz k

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
  have li : r^(k : ℤ) ≤ H := by simpa using lo
  have ui : H < r^((k : ℤ)+1) := by rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast]; exact up
  have ha := norm_pos_iff.mpr (zn hi)
  have bad (hb : (1-‖z‖)*(‖z‖^k/2) < ε) :
      ∃ (w : ℕ → ℂ) (N : ℕ), w 0 = 0 ∧ Driven z ε w ∧ ‖w N - z^k‖ < ‖w N‖ := by
    simpa using loss (k := (k:ℤ)) hr hz hi he (by simpa using hb)
  refine ⟨fun N => ⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨w,hw,hd,h1,h2⟩ := steer (zn hi) he (k:ℤ) N
    simp only [zpow_natCast] at h2
    have t := need hr hz k lo (h w hw hd N le_rfl)
    rw [h1,h2] at t
    rcases lt_abs.mp t with hlt|hlt <;> linarith [pow_pos ha k]
  · intro h w hw hd n hn
    exact to_prefix ((finite_window hr hz hi li ui he N).mpr (by simpa using h) w hw hd n hn)
  · intro h
    by_contra! hb
    obtain ⟨w,N,hw,hd,g⟩ := bad hb
    exact (need hr hz k lo (h w (by rw [hw,norm_zero]; positivity) hd N)).not_ge g.le
  · intro h w hw hd n
    exact to_prefix (unlimited hr hz hi ui (by simpa using h) w (by simpa using hw) hd n)
  · intro h
    obtain ⟨w,N,hw,hd,g⟩ := bad h
    obtain ⟨u,v,hu,er,ez⟩ := prefix_unit hr hz k
    exact ⟨w,N,u,v,hw,hd,hu,er,ez,by rwa [ez]⟩

end PadovanStability
