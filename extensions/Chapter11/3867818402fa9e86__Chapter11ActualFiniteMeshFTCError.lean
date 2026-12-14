import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A genuine finite-mesh Newton-Leibniz estimate using only the
mean-value theorem. No integral, antiderivative existence or
pointwise-convergence premise is hidden in this step. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualRadialMesh
open Set
open scoped BigOperators

def meshPoint (N k : ℕ) : ℝ := (k : ℝ) / (N : ℝ)
def meshWidth (N : ℕ) : ℝ := 1 / (N : ℝ)

theorem actual_mesh_point_zero (N : ℕ) : meshPoint N 0 = 0 := by
  simp [meshPoint]

theorem actual_mesh_point_last {N : ℕ} (hN : 0 < N) : meshPoint N N = 1 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  exact div_self h

theorem actual_mesh_width_pos {N : ℕ} (hN : 0 < N) : 0 < meshWidth N := by
  unfold meshWidth
  exact one_div_pos.mpr (by exact_mod_cast hN)

theorem actual_mesh_cell_width (N k : ℕ) :
    meshPoint N (k+1) - meshPoint N k = meshWidth N := by
  simp only [meshPoint, meshWidth, Nat.cast_add, Nat.cast_one]
  ring

theorem actual_mesh_cell_closed_subinterval {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    Icc (meshPoint N k) (meshPoint N (k+1)) ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : 0 ≤ meshPoint N k := div_nonneg (by positivity) hn0.le
  have hhi : meshPoint N (k+1) ≤ 1 :=
    (div_le_one hn0).2 (by exact_mod_cast hk)
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

theorem actual_mesh_cell_left_mem {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    meshPoint N k ∈ Icc (0 : ℝ) 1 := by
  apply actual_mesh_cell_closed_subinterval hN hk
  refine left_mem_Icc.mpr (sub_nonneg.mp ?_)
  rw [actual_mesh_cell_width]
  exact (actual_mesh_width_pos hN).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def meshAverage (f : ℝ → E) (N : ℕ) : E :=
  meshWidth N • ∑ k ∈ Finset.range N, f (meshPoint N k)

theorem actual_mesh_one_cell_ftc_error
    {N k : ℕ} (hN : 0 < N) (hk : k < N) {f f' : ℝ → E}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) {ε : ℝ}
    (hb : ∀ t ∈ Icc (meshPoint N k) (meshPoint N (k+1)),
      ‖f' t - f' (meshPoint N k)‖ ≤ ε) :
    ‖(f (meshPoint N (k+1)) - f (meshPoint N k)) -
        meshWidth N • f' (meshPoint N k)‖ ≤ ε * meshWidth N := by
  let a := meshPoint N k
  let b := meshPoint N (k+1)
  let R : ℝ → E := fun t => f t - t • f' a
  have hab : a ≤ b := by
    apply sub_nonneg.mp
    change 0 ≤ meshPoint N (k+1) - meshPoint N k
    rw [actual_mesh_cell_width]
    exact (actual_mesh_width_pos hN).le
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt R (f' t - f' a) (Icc a b) t := by
    intro t ht
    have hF := hf t (actual_mesh_cell_closed_subinterval hN hk ht)
    have hL : HasDerivAt (fun z : ℝ => z • f' a) (f' a) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (f' a)
    exact (hF.sub hL).hasDerivWithinAt
  have hM := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun t ht => hb t (Ico_subset_Icc_self ht)) b (right_mem_Icc.2 hab)
  have hR : R b - R a = (f b - f a) - (b-a) • f' a := by
    dsimp [R]
    rw [sub_smul]
    abel
  have hW : b-a = meshWidth N := actual_mesh_cell_width N k
  rw [hR,hW] at hM
  exact hM

theorem actual_equal_mesh_ftc_error
    {N : ℕ} (hN : 0 < N) {f f' : ℝ → E}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) {ε : ℝ}
    (hb : ∀ k < N, ∀ t ∈ Icc (meshPoint N k) (meshPoint N (k+1)),
      ‖f' t - f' (meshPoint N k)‖ ≤ ε) :
    ‖f 1 - f 0 - meshAverage f' N‖ ≤ ε := by
  let R (k : ℕ) := (f (meshPoint N (k+1)) - f (meshPoint N k)) -
    meshWidth N • f' (meshPoint N k)
  have ht := Finset.sum_range_sub (fun k => f (meshPoint N k)) N
  change ∑ k ∈ Finset.range N, (f (meshPoint N (k+1)) - f (meshPoint N k)) =
    f (meshPoint N N) - f (meshPoint N 0) at ht
  rw [actual_mesh_point_last hN, actual_mesh_point_zero] at ht
  have hsum : (∑ k ∈ Finset.range N, R k) = f 1 - f 0 - meshAverage f' N := by
    simp only [R, Finset.sum_sub_distrib, ht, meshAverage, Finset.smul_sum]
  calc
    _ = ‖∑ k ∈ Finset.range N, R k‖ := by rw [hsum]
    _ ≤ ∑ k ∈ Finset.range N, ‖R k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, ε * meshWidth N :=
      Finset.sum_le_sum (fun k hk =>
        actual_mesh_one_cell_ftc_error hN (Finset.mem_range.1 hk) hf
          (hb k (Finset.mem_range.1 hk)))
    _ = ε := by
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, meshWidth]
      field_simp

#print axioms actual_mesh_cell_closed_subinterval
#print axioms actual_mesh_one_cell_ftc_error
#print axioms actual_equal_mesh_ftc_error
end CannasHarness.Smooth.Ch11ActualRadialMesh

