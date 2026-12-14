import CannasHarness.HW20ActualRowGrassmannSignedMetric
import CannasHarness.HW20ActualRowGrassmannIntrinsicJSmooth
import CannasHarness.HW20ActualRowQuotientSymplectic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth coefficient of this same signed metric on the original real
quotient atlas. The pullback through two actual native derivatives is
equal to the original form coefficient evaluated against the actual
J coefficient in the second slot. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetricSmooth

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowRestrictedInvariant
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowQuotientFormCoordinates
open CannasHarness.Smooth.HW20ActualRowQuotientSymplectic
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJCoordinates
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJSmooth
open CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetric

private theorem nativeNegativeFormMetric_smoothOn {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set X} {a : X → E [⋀^Fin 2]→L[ℝ] ℝ} {J : X → E →L[ℝ] E}
    (ha : ContDiffOn ℝ ∞ a S) (hJ : ContDiffOn ℝ ∞ J S) :
    ContDiffOn ℝ ∞ (fun x ↦ nativeNegativeFormMetric (a x) (J x)) S := by
  let F := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  have hC : ContDiff ℝ ∞ (fun b : E [⋀^Fin 2]→L[ℝ] ℝ ↦ nativeTwoSlotCLM E b) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := (E [⋀^Fin 2]→L[ℝ] ℝ)) (F := (E →L[ℝ] E →L[ℝ] ℝ)) (nativeTwoSlotCLM E)
  have hA : ContDiffOn ℝ ∞ (fun x ↦ nativeTwoSlotCLM E (-a x)) S :=
    hC.fun_comp_contDiffOn ha.neg
  have hF : ContDiff ℝ ∞ (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B.flip) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := (E →L[ℝ] E →L[ℝ] ℝ)) (F := (E →L[ℝ] E →L[ℝ] ℝ)) F
  have hFlip : ContDiffOn ℝ ∞ (fun x ↦ (nativeTwoSlotCLM E (-a x)).flip) S :=
    hF.fun_comp_contDiffOn hA
  exact hF.fun_comp_contDiffOn (hFlip.clm_comp hJ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IW" => (𝓘(ℝ,W))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

/-- Pull the actual metric back in both slots by the actual inverse
chart differential, not an independently defined coordinate field. -/
def actualRowIntrinsicSignedMetricInChart (B : OpenPartialHomeomorph Q W) :
    W → W →L[ℝ] W →L[ℝ] ℝ :=
  fun x ↦ let R : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
    (((actualRowIntrinsicSignedMetric (B.symm x)).comp R).flip.comp R).flip

theorem actualRowIntrinsicSignedMetricInChart_eval (B : OpenPartialHomeomorph Q W)
    (x u v : W) :
    let D : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
    actualRowIntrinsicSignedMetricInChart B x u v =
      actualRowIntrinsicSignedMetric (B.symm x) (D u) (D v) := rfl

private theorem oldChart_native_inverse_tangent (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) (x : W) (hx : x ∈ B.target) :
    let R : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
    let P : W →L[ℝ] W := mfderiv IW IW (B : Q → W) (B.symm x)
    R.comp P = ContinuousLinearMap.id ℝ W := by
  letI := actualRowOrbit_isManifold ι κ
  let q := B.symm x
  have hq : q ∈ B.source := B.map_target hx
  have hBx : B q = x := B.right_inv hx
  have hP : MDifferentiableAt IW IW (B : Q → W) q :=
    (contMDiffAt_of_mem_maximalAtlas hB hq).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt IW IW (B.symm : W → Q) (B q) := by
    rw [hBx]
    exact (contMDiffAt_symm_of_mem_maximalAtlas hB hx).mdifferentiableAt (by simp)
  have hE : B.symm ∘ B =ᶠ[𝓝 q] (id : Q → Q) := by
    filter_upwards [B.open_source.mem_nhds hq] with y hy
    exact B.left_inv hy
  have hComp := (mfderiv_comp q hR hP).symm.trans (hE.mfderiv_eq.trans mfderiv_id)
  rw [hBx] at hComp
  exact hComp

/-- Exact two-slot coefficient on the whole real chart target. The
genuine inverse-differential law removes the middle dB⁻¹·dB. -/
theorem actualRowIntrinsicSignedMetricInChart_eq (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) (x : W) (hx : x ∈ B.target) :
    actualRowIntrinsicSignedMetricInChart B x =
      nativeNegativeFormMetric (actualRowQuotientFormInChart B x)
        (actualRowIntrinsicJOldCoefficient B x) := by
  let q := B.symm x
  let P : W →L[ℝ] W := mfderiv IW IW (B : Q → W) q
  let R : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
  let J := actualRowIntrinsicJ q
  have hRP : R.comp P = ContinuousLinearMap.id ℝ W := oldChart_native_inverse_tangent B hB x hx
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [actualRowIntrinsicSignedMetricInChart_eval,actualRowIntrinsicSignedMetric_eval,
    nativeNegativeFormMetric_apply,actualRowQuotientFormInChart,nativeRowTwoForm_comp_eval]
  change -actualRowQuotientPointwiseTwoForm q ![R u,J (R v)] =
    -actualRowQuotientPointwiseTwoForm q ![R u,R ((P.comp (J.comp R)) v)]
  have h : R ((P.comp (J.comp R)) v) = J (R v) :=
    congrArg (fun L : W →L[ℝ] W ↦ L (J (R v))) hRP
  rw [h]

/-- Smoothness in every actual chart of the original real quotient
atlas as a continuous-bilinear-map-valued coefficient, jointly in
both slots rather than merely scalarwise. -/
theorem actualRowIntrinsicSignedMetric_nativeAtlas_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ atlas W Q) :
    ContDiffOn ℝ ∞ (actualRowIntrinsicSignedMetricInChart B) B.target := by
  letI := actualRowOrbit_isManifold ι κ
  exact (nativeNegativeFormMetric_smoothOn (actualRowQuotientForm_nativeAtlas_smooth B hB)
    (actualRowIntrinsicJOldAtlas_smooth B hB)).congr
    (fun x hx ↦ actualRowIntrinsicSignedMetricInChart_eq B (subset_maximalAtlas hB) x hx)

/-- Evaluate the signed fundamental coefficient in the exact original
chart: the equation agrees with the literal negative original CAM. -/
theorem actualRowIntrinsicSignedMetricInChart_fundamental (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) (x u v : W) (hx : x ∈ B.target) :
    actualRowIntrinsicSignedMetricInChart B x (actualRowIntrinsicJOldCoefficient B x u) v =
      (-actualRowQuotientFormInChart B x) ![u,v] := by
  let q := B.symm x
  let P : W →L[ℝ] W := mfderiv IW IW (B : Q → W) q
  let R : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
  let J := actualRowIntrinsicJ q
  have hRP : R.comp P = ContinuousLinearMap.id ℝ W := oldChart_native_inverse_tangent B hB x hx
  rw [actualRowIntrinsicSignedMetricInChart_eval,actualRowQuotientFormInChart]
  change actualRowIntrinsicSignedMetric q (R ((P.comp (J.comp R)) u)) (R v) =
    -((actualRowQuotientPointwiseTwoForm q).compContinuousLinearMap R) ![u,v]
  have h : R ((P.comp (J.comp R)) u) = J (R u) :=
    congrArg (fun L : W →L[ℝ] W ↦ L (J (R u))) hRP
  rw [h,nativeRowTwoForm_comp_eval]
  exact actualRowIntrinsicSignedMetric_fundamental q (R u) (R v)

#print axioms actualRowIntrinsicSignedMetricInChart_eval
#print axioms actualRowIntrinsicSignedMetricInChart_eq
#print axioms actualRowIntrinsicSignedMetric_nativeAtlas_smooth
#print axioms actualRowIntrinsicSignedMetricInChart_fundamental
end CannasHarness.Smooth.HW20ActualRowGrassmannSignedMetricSmooth
