import CannasHarness.HW23ActualHalfspaceOverlap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual derivative rule for transitions between genuine relative
half-plane charts. The inward normal coefficient is strictly positive,
and the positive ambient determinant criterion therefore agrees with
the induced outward-normal-first orientation on the boundary line. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Function Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualBoundaryOrientationTransition
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)
local notation "N" => ((1,0) : P)
local notation "Q" => ((0,1) : P)
private def actualPositiveHalfPlane : Set P := {z | 0 ≤ z.1}
local notation "S" => actualPositiveHalfPlane

def actualRealPlaneDerivativeMatrix (D : P →L[ℝ] P) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(D N).1, (D Q).1; (D N).2, (D Q).2]

private theorem posCone_realHalfPlane {z v : P} (hz : 0 ≤ z.1) (hv : 0 ≤ v.1) :
    v ∈ posTangentConeAt S z := by
  have hConv : Convex ℝ S := by
    intro u hu w hw a b ha hb _
    change 0 ≤ a*u.1+b*w.1
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hw)
  have hv' : z+v ∈ S := by
    change 0 ≤ z.1+v.1
    exact add_nonneg hz hv
  have hcone := sub_mem_posTangentConeAt_of_openSegment_subset
    (hConv.openSegment_subset hz hv')
  rwa [add_sub_cancel_left] at hcone

private theorem firstRow_halfPlaneDerivative
    (T : OpenPartialHomeomorph P P) (z : P) (hz : z ∈ T.source)
    (hz0 : z.1 = 0) (hTz0 : (T z).1 = 0)
    (hS : ∀ w ∈ T.source, 0 ≤ w.1 → 0 ≤ (T w).1)
    (D D' : P →L[ℝ] P)
    (hD : HasFDerivAt T D z) (hD' : HasFDerivAt T.symm D' (T z)) :
    0 < (D N).1 ∧ (D Q).1 = 0 := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hm : IsLocalMinOn (fun w : P => (T w).1) S z := by
    change ∀ᶠ w : P in 𝓝[S] z, (T z).1 ≤ (T w).1
    have he : ∀ᶠ w : P in 𝓝[S] z, w ∈ T.source :=
      mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds hz)
    filter_upwards [he,self_mem_nhdsWithin] with w h₁ h₂
    rw [hTz0]
    exact hS w h₁ h₂
  have hFirst : HasFDerivAt (fun w : P => (T w).1) (L.comp D) z :=
    L.hasFDerivAt.comp z hD
  have hNonneg : 0 ≤ (D N).1 :=
    hm.hasFDerivWithinAt_nonneg hFirst.hasFDerivWithinAt
      (posCone_realHalfPlane hz0.ge (show (0 : ℝ) ≤ 1 from zero_le_one))
  have hTangent : (D Q).1 = 0 :=
    hm.hasFDerivWithinAt_eq_zero hFirst.hasFDerivWithinAt
      (posCone_realHalfPlane hz0.ge (show (0 : ℝ) ≤ 0 from le_rfl))
      (posCone_realHalfPlane hz0.ge (show (0 : ℝ) ≤ -0 by simp))
  have hAt : HasFDerivAt T D (T.symm (T z)) := by rwa [T.left_inv hz]
  have hNear : (T ∘ T.symm : P → P) =ᶠ[𝓝 (T z)] id := by
    filter_upwards [T.open_target.mem_nhds (T.map_source hz)] with v hv
    exact T.right_inv hv
  have hRight : D.comp D' = ContinuousLinearMap.id ℝ P :=
    (hNear.hasFDerivAt_iff.mp (hAt.comp (T z) hD')).unique (hasFDerivAt_id (T z))
  refine ⟨lt_of_le_of_ne hNonneg (Ne.symm ?_),hTangent⟩
  intro hZero
  have hFirstZero (v : P) : (D v).1 = 0 := by
    have hv : v = v.1 • N + v.2 • Q := by
      apply Prod.ext <;> simp
    rw [hv,map_add,map_smul,map_smul]
    change v.1 * (D N).1 + v.2 * (D Q).1 = 0
    rw [hZero,hTangent]
    ring
  have hOne := congrArg (fun V : P →L[ℝ] P => (V N).1) hRight
  change (D (D' N)).1 = 1 at hOne
  rw [hFirstZero] at hOne
  exact zero_ne_one hOne

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

/-- Exact ambient overlap derivative in the ordered standard plane
basis, and the derivative of the genuine relative transition along its
actual boundary coordinate. The sign criterion uses the stock 2 by 2
matrix determinant; outward is -N, so the positive induced direction is
-Q on a positively oriented chart. -/
theorem actualRestrictedHalfspaceBoundary_orientation {A : Set M}
    (a₀ : A) (H K : OpenPartialHomeomorph M P)
    (hH : IsHalfspaceChartFor A H) (hK : IsHalfspaceChartFor A K)
    (hHs : ContMDiffOn IE IP ∞ H H.source)
    (hHi : ContMDiffOn IP IE ∞ H.symm H.target)
    (hKs : ContMDiffOn IE IP ∞ K K.source)
    (hKi : ContMDiffOn IP IE ∞ K.symm K.target)
    (z : P) (hz : z ∈ (ambientHalfspaceTransition H K).source) (hz0 : z.1 = 0) :
    let T := ambientHalfspaceTransition H K
    let D := fderiv ℝ (T : P → P) z
    let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
    0 < (D N).1 ∧ (D Q).1 = 0 ∧
      HasDerivAt (fun s : ℝ => (R ⟨(0,s),le_rfl⟩ : P).2) (D Q).2 z.2 ∧
      (Matrix.det (actualRealPlaneDerivativeMatrix D) = (D N).1 * (D Q).2) ∧
      (0 < Matrix.det (actualRealPlaneDerivativeMatrix D) ↔ (D (-Q)).2 < 0) := by
  let T := ambientHalfspaceTransition H K
  let D := fderiv ℝ (T : P → P) z
  let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
  have hS := ambientHalfspaceTransition_preservesSideAndBoundary H K hH hK z hz
  have hTz0 : (T z).1 = 0 := hS.2.2.mp hz0
  obtain ⟨_,_,_,_,hTs,hTi⟩ := restrictedHalfspaceTransition_compatible a₀ H K
    hH hK hHs hHi hKs hKi
  have hz' : T z ∈ T.target := T.map_source hz
  have hDz : HasFDerivAt T D z :=
    ((hTs.differentiableOn (by simp) z hz).differentiableAt
      (T.open_source.mem_nhds hz)).hasFDerivAt
  have hDi := ((hTi.differentiableOn (by simp) (T z) hz').differentiableAt
    (T.open_target.mem_nhds hz')).hasFDerivAt
  obtain ⟨hNorm,hTang⟩ := firstRow_halfPlaneDerivative T z hz hz0 hTz0
    (fun w hw => (ambientHalfspaceTransition_nonneg H K hH hK w hw).mp) _ _ hDz hDi
  have hDet : Matrix.det (actualRealPlaneDerivativeMatrix D) = (D N).1 * (D Q).2 := by
    rw [actualRealPlaneDerivativeMatrix,Matrix.det_fin_two_of,hTang,zero_mul,sub_zero]
  refine ⟨hNorm,hTang,?_,hDet,?_⟩
  · let line : ℝ →L[ℝ] P := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hzL : line z.2 = z := by
      apply Prod.ext
      · exact hz0.symm
      · rfl
    have hTD : HasFDerivAt (fun w : P => (T w).2) (L.comp D) (line z.2) := by
      rw [hzL]
      exact L.hasFDerivAt.comp z hDz
    have hTD' : HasDerivAt (fun s : ℝ => (T (0,s)).2) (D Q).2 z.2 :=
      (hTD.comp z.2 (line.hasFDerivAt)).hasDerivAt
    have hm : ∀ᶠ s : ℝ in 𝓝 z.2, line s ∈ T.source :=
      line.continuous.continuousAt.tendsto.eventually (by rw [hzL]; exact T.open_source.mem_nhds hz)
    have he : (fun s : ℝ => (R ⟨(0,s),le_rfl⟩ : P).2) =ᶠ[𝓝 z.2]
        (fun s : ℝ => (T (0,s)).2) := by
      filter_upwards [hm] with s hs
      have h := restrictedHalfspaceTransition_apply a₀ H K hH hK
        (⟨(0,s),le_rfl⟩ : ClosedRadialHalfPlane) hs
      exact congrArg Prod.snd h
    exact he.hasDerivAt_iff.mpr hTD'
  · rw [hDet,map_neg]
    change 0 < (D N).1 * (D Q).2 ↔ -((D Q).2) < 0
    rw [neg_lt_zero]
    exact mul_pos_iff_of_pos_left hNorm

#print axioms actualRestrictedHalfspaceBoundary_orientation
end CannasHarness.Smooth.HW23ActualBoundaryOrientationTransition
