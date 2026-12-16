module
public import Padovan.Noise
@[expose] public section
-- Substitution, weights and nested stages adapted from Chiral Padovan Histories (MIT).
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

@[simp] theorem S_nil : S [] = [] := rfl

@[simp] theorem S_cons (x : Letter) (w : List Letter) : S (x :: w) = s x ++ S w := rfl
theorem one_le_length_s (x : Letter) : 1 ≤ (s x).length := by cases x <;> simp [s]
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

@[simp] theorem wordValue_nil (r : R) : wordValue r [] = 0 := rfl

@[simp] theorem wordValue_cons (r : R) (x : Letter) (w : List Letter) :
    wordValue r (x::w) = power r x + wordValue r w := rfl

@[simp] theorem wordValue_append (r : R) (u v : List Letter) :
    wordValue r (u++v) = wordValue r u + wordValue r v := by
  simp [wordValue]

/-- Endpoint sums do not retain word order. -/
@[simp] theorem wordValue_reverse (r : R) (w : List Letter) :
    wordValue r w.reverse = wordValue r w := by simp [wordValue]

theorem wordValue_letter_subst (r : R) (hr : r^3=r+1) (x : Letter) :
    wordValue r (s x) = r * power r x := by
  cases x <;> simp [s, wordValue, power]
  · ring
  · rw [← pow_succ']
    simpa [add_comm] using hr.symm

/-- Inflation covariance of the endpoint of each finite block. -/
theorem wordValue_subst (r : R) (hr : r^3=r+1) (w : List Letter) :
    wordValue r (S w) = r * wordValue r w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [S_cons, wordValue_append, wordValue_letter_subst r hr, ih, wordValue_cons]
    ring

theorem wordValue_iterate (r : R) (hr : r^3=r+1) (n : ℕ) (w : List Letter) :
    wordValue r (S^[n] w) = r^n * wordValue r w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', wordValue_subst r hr, ih]
    ring
end Weights
end PDT.PadovanClock
namespace PDT.PadovanStream

open PDT.Padovan PDT.Padovan.Letter

theorem subst_append (u v : List Letter) : S (u++v) = S u ++ S v := by
  induction u with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

theorem iterate_append (n : ℕ) (u v : List Letter) :
    S^[n] (u++v) = S^[n] u ++ S^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, subst_append,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem subst_length_le (w : List Letter) : w.length ≤ (S w).length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx := one_le_length_s x
    simp only [S_cons, List.length_append, List.length_cons]
    omega

theorem iterate_length_le (n : ℕ) (w : List Letter) : w.length ≤ (S^[n] w).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subst_length_le _)

theorem subst_three_a : S^[3] [a] = [a,b] := by decide

def U (n : ℕ) : List Letter := S^[3*n] [a]

theorem U_succ (n : ℕ) : U (n+1) = U n ++ S^[3*n] [b] := by
  unfold U
  rw [show 3*(n+1)=3*n+3 by omega, Function.iterate_add_apply,
    subst_three_a, show [a,b] = [a]++[b] by rfl, iterate_append]

theorem U_suffix_nonempty (n : ℕ) : S^[3*n] [b] ≠ [] := by
  intro h
  have hl := iterate_length_le (3*n) [b]
  simp [h] at hl

theorem U_length (n : ℕ) : n+1 ≤ (U n).length := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have hl := iterate_length_le (3*n) [b]
    rw [U_succ, List.length_append]
    simp only [List.length_singleton] at hl
    omega

theorem U_prefix_succ (n : ℕ) : U n <+: U (n+1) := by
  rw [U_succ]
  exact List.prefix_append _ _

theorem U_prefix_mono {m n : ℕ} (hmn : m≤n) : U m <+: U n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n hmn ih => exact ih.trans (U_prefix_succ n)
end PDT.PadovanStream

noncomputable section
open PDT PDT.Padovan PDT.Padovan.Letter PDT.PadovanClock PDT.PadovanStream
namespace PlasticGap

/-- At every nonnegative level the unit occurs between two prefixes of
a finite stage. The prefixes persist at all larger stages. -/
theorem occurs (k : ℕ) : ∃ u : List Letter, ∀ j ≥ k/3 + 2, (u ++ S^[k] [a]) <+: U j := by
  suffices h : ∃ u : List Letter, (u ++ S^[k] [a]) <+: U (k/3+2) by
    obtain ⟨u,hu⟩ := h
    exact ⟨u,fun j hj => hu.trans (U_prefix_mono hj)⟩
  let m := k/3
  have hU : U (k/3+2) = S^[3*m] [a,b,b,c] := by
    unfold U
    rw [show 3*(k/3+2) = 3*m+6 by unfold m; omega,Function.iterate_add_apply]
    rfl
  rw [hU]
  have hcases : k = 3*m ∨ k = 3*m + 1 ∨ k = 3*m + 2 := by unfold m; omega
  rcases hcases with h|h|h
  · refine ⟨[],?_⟩
    rw [h,List.nil_append,show [a,b,b,c] = [a] ++ [b,b,c] by rfl,iterate_append]
    exact List.prefix_append _ _
  · refine ⟨S^[3*m] [a],?_⟩
    rw [h,Function.iterate_add_apply,show S^[1] [a] = [b] by rfl,← iterate_append,
      show [a,b,b,c] = ([a] ++ [b]) ++ [b,c] by rfl,iterate_append (3*m) ([a]++[b]) [b,c]]
    exact List.prefix_append _ _
  · refine ⟨S^[3*m] [a,b,b],?_⟩
    rw [h,Function.iterate_add_apply,show S^[2] [a] = [c] by rfl,← iterate_append]
    exact List.prefix_refl _

theorem value_unit {R : Type*} [CommSemiring R] (t : R) (ht : t^3=t+1) (k : ℕ) :
    wordValue t (S^[k] [a]) = t^k := by
  rw [wordValue_iterate t ht]; simp [power]

theorem represent (r : ℝ) (z : ℂ) (u : List Letter) :
    ∃ p : Label, embed r p = wordValue r u ∧ embed z p = wordValue z u := by
  induction u with
  | nil => exact ⟨0,by simp [embed],by simp [embed]⟩
  | cons x u ih =>
    obtain ⟨⟨i,j,k⟩,hi,hj⟩ := ih
    rw [wordValue_cons,wordValue_cons,← hi,← hj]
    cases x with
    | a => exact ⟨(i+1,j,k),by simp [embed,power]; ring,by simp [embed,power]; ring⟩
    | b => exact ⟨(i,j+1,k),by simp [embed,power]; ring,by simp [embed,power]; ring⟩
    | c => exact ⟨(i,j,k+1),by simp [embed,power]; ring,by simp [embed,power]; ring⟩

/-- One error vector is tested at either end of any eligible pair of
prefixes. Prefixes can occur at different stages since the stages nest. -/
def PrefixCorrect (r : ℝ) (z : ℂ) (H : ℝ) (x : ℂ) : Prop :=
  ∀ (j : ℕ) (u v : List Letter), u <+: U j → v <+: U j →
    wordValue r u ≠ wordValue r v → |wordValue r v - wordValue r u| ≤ H →
    ‖x‖ < ‖x - (wordValue z v - wordValue z u)‖

theorem to_prefix {r H : ℝ} {z x : ℂ} (h : Correct r z H x) : PrefixCorrect r z H x := by
  intro j u v _ _ hne hw
  obtain ⟨p,pr,pz⟩ := represent r z u
  obtain ⟨q,qr,qz⟩ := represent r z v
  have hp : q ≠ p := by intro he; apply hne; rw [← pr,← qr,he]
  have t := h (q-p) (sub_ne_zero.mpr hp) (by rwa [embed_sub,pr,qr])
  rwa [embed_sub,pz,qz] at t

theorem prefix_unit {r : ℝ} {z : ℂ} (hr : r^3=r+1) (hz : z^3=z+1) (k : ℕ) :
    ∃ u v : List Letter, (∀ j ≥ k/3+2, u <+: U j ∧ v <+: U j) ∧
      wordValue r v - wordValue r u = r^k ∧ wordValue z v - wordValue z u = z^k := by
  obtain ⟨u,h⟩ := occurs k
  refine ⟨u,u ++ S^[k] [a],fun j hj => ⟨(List.prefix_append _ _).trans (h j hj),h j hj⟩,?_,?_⟩
  · rw [wordValue_append,value_unit r hr]; ring
  · rw [wordValue_append,value_unit z hz]; ring

theorem need {r H : ℝ} {z x : ℂ} (hr : r^3=r+1) (hz : z^3=z+1)
    (k : ℕ) (hk : r^k ≤ H) (h : PrefixCorrect r z H x) : ‖x‖ < ‖x - z^k‖ := by
  obtain ⟨u,v,hu,er,ez⟩ := prefix_unit hr hz k
  obtain ⟨i,j⟩ := hu (k/3+2) le_rfl
  have hp : 0 < r := lt_trans one_pos (one_lt_root hr)
  have hne : wordValue r u ≠ wordValue r v := by
    intro e
    rw [e,sub_self] at er
    exact (pow_pos hp k).ne er
  have t := h _ _ _ i j hne (by rw [er,abs_of_pos (pow_pos hp k)]; exact hk)
  rwa [ez] at t

end PlasticGap
