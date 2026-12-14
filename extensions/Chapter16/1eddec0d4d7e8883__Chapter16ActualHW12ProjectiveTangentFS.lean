import CannasHarness.Chapter16ActualHW12ProjectivePivotOverlap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The two literal pivot chart forms have equal values on the same
actual projective tangent fiber. Both forward derivatives are true
manifold derivatives in the native all-one quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section

open Set Function Filter ChartedSpace IsManifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "I" => 𝓘(ℝ,V)
local notation "i₀" => (0 : Fin (n+1+1))
local notation "i₁" => (Fin.succ (0 : Fin (n+1)))
local notation "C₀" => ordinaryStdChart i₀
local notation "C₁" => ordinaryStdChart i₁

local instance hw12ProjectiveActualChartedSpace (n : ℕ) :
    ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

theorem hw12Projective_same_atlas_isManifold_real (n : ℕ) :
    IsManifold (𝓘(ℝ,HW12ChartCoord n)) ∞ (ActualOrdinaryProjective (n+1)) := by
  apply isManifold_of_contDiffOn (𝓘(ℝ,HW12ChartCoord n)) ∞ (ActualOrdinaryProjective (n+1))
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  have h : ContDiffOn ℝ ∞ (((ordinaryStdChart i).symm.trans (ordinaryStdChart j)) :
      HW12ChartCoord n → HW12ChartCoord n)
      ((ordinaryStdChart i).symm.trans (ordinaryStdChart j)).source :=
    ((ordinaryStdTransition_contDiff i j).restrict_scalars ℝ).of_le (by simp)
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ] using h

local instance (n : ℕ) :
    IsManifold (𝓘(ℝ,HW12ChartCoord n)) ∞ (ActualOrdinaryProjective (n+1)) :=
  hw12Projective_same_atlas_isManifold_real n

theorem hw12ProjectiveActualPivot_mdifferentiableAt (i : Fin (n+1+1))
    {q : Q} (hq : q ∈ (ordinaryStdChart i).source) :
    MDifferentiableAt I I (ordinaryStdChart i : Q → V) q := by
  have hh : ordinaryStdChart i ∈ atlas V Q := mem_range_self i
  have hm : ordinaryStdChart i ∈ maximalAtlas I ∞ Q := subset_maximalAtlas hh
  exact (contMDiffAt_of_mem_maximalAtlas hm hq).mdifferentiableAt (by simp)

theorem hw12ProjectiveZeroToOne_at_common_point (q : Q)
    (h₀ : q ∈ (C₀).source) (h₁ : q ∈ (C₁).source) :
    C₀ q ∈ (hw12ProjectiveZeroToOne n).source ∧ hw12ProjectiveZeroToOne n (C₀ q) = C₁ q := by
  constructor
  · change C₀ q ∈ (C₀).target ∧ (C₀).symm (C₀ q) ∈ (C₁).source
    exact ⟨(C₀).map_source h₀,((C₀).left_inv h₀).symm ▸ h₁⟩
  · change C₁ ((C₀).symm (C₀ q)) = C₁ q
    rw [(C₀).left_inv h₀]

theorem hw12ProjectiveZeroToOne_manifold_derivative (q : Q)
    (h₀ : q ∈ (C₀).source) (h₁ : q ∈ (C₁).source) :
    mfderiv I I (C₁ : Q → V) q =
      (fderiv ℝ (hw12ProjectiveZeroToOne n : V → V) (C₀ q)).comp
        (mfderiv I I (C₀ : Q → V) q) := by
  let T := hw12ProjectiveZeroToOne n
  have ht : C₀ q ∈ T.source := (hw12ProjectiveZeroToOne_at_common_point q h₀ h₁).1
  have hs : IsOpen ((C₀).source ∩ (C₁).source) := (C₀).open_source.inter (C₁).open_source
  have hEq : EqOn ((T : V → V) ∘ (C₀ : Q → V)) (C₁ : Q → V) ((C₀).source ∩ (C₁).source) :=
    fun y hy => (hw12ProjectiveZeroToOne_at_common_point y hy.1 hy.2).2
  have he : ((T : V → V) ∘ (C₀ : Q → V)) =ᶠ[𝓝 q] (C₁ : Q → V) :=
    hEq.eventuallyEq_of_mem (hs.mem_nhds ⟨h₀,h₁⟩)
  have hT : ContDiffOn ℝ ∞ (T : V → V) T.source :=
    ((ordinaryStdTransition_contDiff i₀ i₁).restrict_scalars ℝ).of_le (by simp)
  have hd : DifferentiableAt ℝ (T : V → V) (C₀ q) :=
    (hT.contDiffAt (T.open_source.mem_nhds ht)).differentiableAt (by simp)
  have hc := mfderiv_comp q hd.mdifferentiableAt (hw12ProjectiveActualPivot_mdifferentiableAt i₀ h₀)
  rw [mfderiv_eq_fderiv] at hc
  have hdEq : mfderiv I I ((T : V → V) ∘ (C₀ : Q → V)) q =
      mfderiv I I (C₁ : Q → V) q := he.mfderiv_eq
  exact hdEq.symm.trans hc

def hw12ProjectiveFSPivotPairing (i : Fin (n+1+1)) (q : Q) :
    TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  (hw12ActualAmbientFS (ordinaryStdChart i q)).compContinuousLinearMap
    (mfderiv I I (ordinaryStdChart i : Q → V) q)

theorem hw12ProjectivePivotFS_pairings_agree_on_actual_overlap (q : Q)
    (h₀ : q ∈ (C₀).source) (h₁ : q ∈ (C₁).source) :
    hw12ProjectiveFSPivotPairing i₁ q = hw12ProjectiveFSPivotPairing i₀ q := by
  have H := hw12ProjectiveZeroToOne_at_common_point q h₀ h₁
  have hd := hw12ProjectiveZeroToOne_manifold_derivative q h₀ h₁
  have hf := hw12ProjectiveZeroToOne_normalized_FS (C₀ q) H.1
  unfold hw12ProjectiveFSPivotPairing
  rw [hd, ← H.2]
  ext v
  exact DFunLike.congr_fun hf (fun j => mfderiv I I (C₀ : Q → V) q (v j))

#print axioms hw12Projective_same_atlas_isManifold_real
#print axioms hw12ProjectiveActualPivot_mdifferentiableAt
#print axioms hw12ProjectiveZeroToOne_at_common_point
#print axioms hw12ProjectiveZeroToOne_manifold_derivative
#print axioms hw12ProjectiveFSPivotPairing
#print axioms hw12ProjectivePivotFS_pairings_agree_on_actual_overlap

end CannasHarness.Ch16HW12Log
