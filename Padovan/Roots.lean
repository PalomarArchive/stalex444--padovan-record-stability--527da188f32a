module
public import Padovan.Gap
@[expose] public section
noncomputable section
namespace PlasticGap
-- Cubic existence proof adapted from InflationDimension.Instances (MIT).
theorem exists_rho_box : ∃ r : ℝ, 13247 / 10000 < r ∧ r < 13248 / 10000 ∧ r ^ 3 = r + 1 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 3 - t - 1)
      (Set.Icc (13247 / 10000) (13248 / 10000)) := by fun_prop
  have h := intermediate_value_Ioo (by norm_num : (13247 / 10000 : ℝ) ≤ 13248 / 10000) hc
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun t : ℝ => t ^ 3 - t - 1) (13247 / 10000))
      ((fun t : ℝ => t ^ 3 - t - 1) (13248 / 10000)) := by
    constructor <;> norm_num
  obtain ⟨r, hr, hr0⟩ := h h0
  exact ⟨r, hr.1, hr.2, by simp only at hr0; linarith⟩
/-- The root in the upper half plane of `x² + b x + c` (when `b² < 4c`). -/
def upperRoot (b c : ℝ) : ℂ := ⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩

theorem upperRoot_im_pos {b c : ℝ} (h : b ^ 2 < 4 * c) : 0 < (upperRoot b c).im := by
  have := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 4 * c - b ^ 2)
  simp only [upperRoot]
  linarith

theorem upperRoot_add_star (b c : ℝ) : upperRoot b c + star (upperRoot b c) = -b := by
  apply Complex.ext <;> simp [upperRoot]

theorem upperRoot_mul_star {b c : ℝ} (h : b ^ 2 < 4 * c) :
    upperRoot b c * star (upperRoot b c) = c := by
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 4 * c - b ^ 2)
  apply Complex.ext <;> simp [upperRoot, Complex.mul_re, Complex.mul_im]
  · nlinarith
  · ring

theorem upperRoot_quad {b c : ℝ} (h : b ^ 2 < 4 * c) :
    upperRoot b c ^ 2 + b * upperRoot b c + c = 0 := by
  linear_combination upperRoot b c * upperRoot_add_star b c - upperRoot_mul_star h


theorem roots : ∃ (r : ℝ) (z : ℂ), r^3 = r+1 ∧ z^3 = z+1 ∧ z.im ≠ 0 := by
  obtain ⟨r,hl,hu,hr⟩ := exists_rho_box
  have hd : r^2 < 4 * (r^2 - 1) := by nlinarith
  have hq := upperRoot_quad hd
  have eh : (r : ℂ)^3 = r+1 := by exact_mod_cast hr
  refine ⟨r,upperRoot r (r^2-1),hr,?_,(upperRoot_im_pos hd).ne'⟩
  push_cast at hq
  linear_combination (upperRoot r (r^2-1) - r) * hq + eh
end PlasticGap
