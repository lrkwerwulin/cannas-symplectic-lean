import CannasHarness.Chapter16ActualAllProjectiveFSOverlaps
import CannasHarness.Chapter16ActualHW12ProjectiveTangentFS

/-! On the genuine same native projective tangent carrier, the
normalized ambient pairing pulled by any valid pivot gives a
unique global pointwise field. This does not assert smoothness
or closedness in a bundle-of-forms interface. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1530000
noncomputable section

open Set Function Filter ChartedSpace IsManifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "I" => 𝓘(ℝ,V)

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

local instance (n : ℕ) :
    IsManifold (𝓘(ℝ,HW12ChartCoord n)) ∞ (ActualOrdinaryProjective (n+1)) :=
  hw12Projective_same_atlas_isManifold_real n

theorem hw12ActualProjectiveTransition_at_common_point (i j : H) (q : Q)
    (hi : q ∈ (ordinaryStdChart i).source) (hj : q ∈ (ordinaryStdChart j).source) :
    ordinaryStdChart i q ∈ (hw12ActualProjectiveTransition i j).source ∧
      hw12ActualProjectiveTransition i j (ordinaryStdChart i q) = ordinaryStdChart j q := by
  let A := ordinaryStdChart i
  let B := ordinaryStdChart j
  constructor
  · change A q ∈ A.target ∧ A.symm (A q) ∈ B.source
    exact ⟨A.map_source hi,(A.left_inv hi).symm ▸ hj⟩
  · change B (A.symm (A q)) = B q
    rw [A.left_inv hi]

theorem hw12ActualProjectiveTransition_real_manifold_derivative (i j : H) (q : Q)
    (hi : q ∈ (ordinaryStdChart i).source) (hj : q ∈ (ordinaryStdChart j).source) :
    mfderiv I I (ordinaryStdChart j : Q → V) q =
      (fderiv ℝ (hw12ActualProjectiveTransition i j : V → V) (ordinaryStdChart i q)).comp
        (mfderiv I I (ordinaryStdChart i : Q → V) q) := by
  let T := hw12ActualProjectiveTransition i j
  let A := ordinaryStdChart i
  let B := ordinaryStdChart j
  have ht : A q ∈ T.source := (hw12ActualProjectiveTransition_at_common_point i j q hi hj).1
  have hEq : EqOn ((T : V → V) ∘ (A : Q → V)) (B : Q → V) (A.source ∩ B.source) :=
    fun y hy => (hw12ActualProjectiveTransition_at_common_point i j y hy.1 hy.2).2
  have he := hEq.eventuallyEq_of_mem ((A.open_source.inter B.open_source).mem_nhds ⟨hi,hj⟩)
  have hd : DifferentiableAt ℝ (T : V → V) (A q) :=
    ((hw12ActualProjectiveTransition_real_smooth i j).contDiffAt
      (T.open_source.mem_nhds ht)).differentiableAt (by simp)
  have hc := mfderiv_comp q hd.mdifferentiableAt (hw12ProjectiveActualPivot_mdifferentiableAt i hi)
  rw [mfderiv_eq_fderiv] at hc
  have hE : mfderiv I I ((T : V → V) ∘ (A : Q → V)) q = mfderiv I I (B : Q → V) q :=
    he.mfderiv_eq
  exact hE.symm.trans hc

theorem hw12ActualProjective_all_native_tangent_pairings (i j : H) (q : Q)
    (hi : q ∈ (ordinaryStdChart i).source) (hj : q ∈ (ordinaryStdChart j).source) :
    hw12ProjectiveFSPivotPairing j q = hw12ProjectiveFSPivotPairing i q := by
  have H0 := hw12ActualProjectiveTransition_at_common_point i j q hi hj
  have hd := hw12ActualProjectiveTransition_real_manifold_derivative i j q hi hj
  have hf := hw12ActualProjective_all_overlap_FS i j (ordinaryStdChart i q) H0.1
  unfold hw12ProjectiveFSPivotPairing
  rw [hd, ← H0.2]
  ext v
  exact DFunLike.congr_fun hf (fun l => mfderiv I I (ordinaryStdChart i : Q → V) q (v l))

variable (n) in
def hw12ActualProjectiveGlobalPointwiseFS :
    (q : Q) → TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  fun q => hw12ProjectiveFSPivotPairing (Classical.choose (ordinaryStdChart_covers q)) q

theorem hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot (i : H) (q : Q)
    (hi : q ∈ (ordinaryStdChart i).source) :
    hw12ActualProjectiveGlobalPointwiseFS n q = hw12ProjectiveFSPivotPairing i q :=
  hw12ActualProjective_all_native_tangent_pairings
    i (Classical.choose (ordinaryStdChart_covers q)) q hi (Classical.choose_spec (ordinaryStdChart_covers q))

variable (n) in
theorem hw12ActualProjectiveGlobalPointwiseFS_unique :
    ∃! F : (q : Q) → TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ (i : H) (q : Q), q ∈ (ordinaryStdChart i).source →
        F q = hw12ProjectiveFSPivotPairing i q := by
  refine ⟨hw12ActualProjectiveGlobalPointwiseFS n, hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot, ?_⟩
  intro G h
  funext q
  obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
  exact (h i q hi).trans (hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot i q hi).symm

#print axioms hw12ActualProjectiveTransition_at_common_point
#print axioms hw12ActualProjectiveTransition_real_manifold_derivative
#print axioms hw12ActualProjective_all_native_tangent_pairings
#print axioms hw12ActualProjectiveGlobalPointwiseFS
#print axioms hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot
#print axioms hw12ActualProjectiveGlobalPointwiseFS_unique

end CannasHarness.Ch16HW12Log
