import CannasHarness.Chapter24ActualSO3NativeShiftGaugeProduct
import CannasHarness.Chapter24ActualSO3NativeShiftGaugeLocalSmooth

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The actual SO(3) gauge frame is intrinsically smooth in the original slices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrameSmooth

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftedZeroChart
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeLocalSmooth

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0} {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
local notation "Kl" => (ActualAngularRadiusKernel q)
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IK" => (𝓘(ℝ,ActualAngularRadiusKernel q))
local notation "IP" => (𝓘(ℝ,Position))

local instance levelKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance levelKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker

/-- Native frame on the actual level window. The total extension by
identity outside the chart window has no geometric role. -/
def actualShiftGaugeFrameOnSlice (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) (u : Kl) : G := by
  classical
  exact if hu : u ∈ actualShiftedSliceWindow A B g then
    actualShiftGaugeFrame hx ⟨actualShiftedSliceInclusion A B g u,
      actualShiftedSliceInclusion_zero A B g hr u hu⟩ else 1

theorem actualShiftGaugeFrameOnSlice_exact
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x)
    (u : Kl) (hu : u ∈ actualShiftedSliceWindow A B g) :
    actualShiftGaugeFrameOnSlice A B g hr u =
      actualShiftGaugeFrame hx ⟨actualShiftedSliceInclusion A B g u,
        actualShiftedSliceInclusion_zero A B g hr u hu⟩ := by
  simp only [actualShiftGaugeFrameOnSlice,dif_pos hu]

private def positionEntries : Position ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private theorem positionEntry_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {u : E → Position}
    (h : ContDiffOn ℝ ∞ u S) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun a => u a i) S :=
  (contDiffOn_pi.mp (positionEntries.contDiff.comp_contDiffOn h)) i

private theorem physicalCross_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {u v : E → Position}
    (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S) :
    ContDiffOn ℝ ∞ (fun a => bookCross (u a) (v a)) S := by
  let w := fun a : E => ![
    u a 1 * v a 2 - u a 2 * v a 1,
    u a 2 * v a 0 - u a 0 * v a 2,
    u a 0 * v a 1 - u a 1 * v a 0]
  have hw : ContDiffOn ℝ ∞ w S := by
    apply contDiffOn_pi.mpr
    intro j
    fin_cases j
    · exact ((positionEntry_smooth hu 1).mul (positionEntry_smooth hv 2)).sub
        ((positionEntry_smooth hu 2).mul (positionEntry_smooth hv 1))
    · exact ((positionEntry_smooth hu 2).mul (positionEntry_smooth hv 0)).sub
        ((positionEntry_smooth hu 0).mul (positionEntry_smooth hv 2))
    · exact ((positionEntry_smooth hu 0).mul (positionEntry_smooth hv 1)).sub
        ((positionEntry_smooth hu 1).mul (positionEntry_smooth hv 0))
  exact positionEntries.symm.contDiff.comp_contDiffOn hw

private def matrixFromEntryLinear :
    (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat :=
  (Matrix.ofLinearEquiv ℝ : (Fin 3 → Fin 3 → ℝ) ≃ₗ[ℝ] Mat).toLinearMap.toContinuousLinearMap

private theorem physicalColumns_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {u v n : E → Position}
    (hu : ContDiffOn ℝ ∞ u S) (hv : ContDiffOn ℝ ∞ v S) (hn : ContDiffOn ℝ ∞ n S) :
    ContDiffOn ℝ ∞ (fun a => Matrix.of
      (fun i j => ((![u a,v a,n a] : Fin 3 → Position) j) i)) S := by
  have h : ContDiffOn ℝ ∞
      (fun a => fun i j => ((![u a,v a,n a] : Fin 3 → Position) j) i) S := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    fin_cases j
    · exact positionEntry_smooth hu i
    · exact positionEntry_smooth hv i
    · exact positionEntry_smooth hn i
  exact matrixFromEntryLinear.contDiff.comp_contDiffOn h

/-- Smoothness of the true matrix-valued gauge in every original level chart. -/
theorem actualShiftGaugeFrameOnSlice_matrix_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    ContDiffOn ℝ ∞ (fun k => (actualShiftGaugeFrameOnSlice A B g hr k).val)
      (actualShiftedSliceWindow A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  let I := actualShiftedSliceInclusion A B g
  let S := actualShiftedSliceWindow A B g
  let y := fun k : Kl => (I k).1.proj
  let a := fun k : Kl => (I k).2.val
  let u := fun k : Kl => ‖y k‖⁻¹ • y k
  let n := fun k : Kl => ‖x‖⁻¹ • a k
  let v := fun k : Kl => bookCross (n k) (u k)
  have hI : ContMDiffOn IK IS ∞ I S := actualShiftedSliceInclusion_smooth A B g
  have hCot : ContMDiffOn IK IC ∞ (fun k : Kl => (I k).1) S :=
    contMDiff_fst.comp_contMDiffOn hI
  have hYC : ContDiffOn ℝ ∞ (fun k => cotCoords (I k).1) S :=
    (cotCoords_smooth.comp_contMDiffOn hCot).contDiffOn
  have hy : ContDiffOn ℝ ∞ y S := hYC.fst
  have hOC : ContMDiffOn IK IO ∞ (fun k : Kl => (I k).2) S :=
    contMDiff_snd.comp_contMDiffOn hI
  have ha : ContDiffOn ℝ ∞ a S :=
    ((actualCoadjointRotated_inclusion_smooth A).comp_contMDiffOn hOC).contDiffOn
  have hn : ContDiffOn ℝ ∞ n S :=
    (show ContDiffOn ℝ ∞ (fun _ : Kl => ‖x‖⁻¹) S from contDiff_const.contDiffOn).smul ha
  have hradi : ContDiffOn ℝ ∞ (fun k => ‖y k‖) S :=
    (actualShiftGaugeSliceRadialPair_smooth A B g hr).fst
  have hnz (k : Kl) (hk : k ∈ S) : ‖y k‖ ≠ 0 := by
    let z : ActualShiftedZero x := ⟨I k,actualShiftedSliceInclusion_zero A B g hr k hk⟩
    exact (actualShiftGaugeRadius_pos hx z).ne'
  have hu : ContDiffOn ℝ ∞ u S := (hradi.inv hnz).smul hy
  have hv : ContDiffOn ℝ ∞ v S := physicalCross_smooth hn hu
  apply (physicalColumns_smooth hu hv hn).congr
  intro k hk
  rw [actualShiftGaugeFrameOnSlice_exact A B g hr k hk]
  ext i j
  exact actualShiftGaugeFrame_columns hx _ i j

private theorem actualSO3_contMDiffOn_of_smoothMatrix {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (f : E → G)
    (h : ContDiffOn ℝ ∞ (fun e => (f e).val) S) : ContMDiffOn 𝓘(ℝ,E) IG ∞ f S := by
  have hC : ContinuousOn f S := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr h.continuousOn
  intro e he
  apply contMDiffWithinAt_iff_target.mpr
  refine ⟨hC e he,?_⟩
  have hSmooth : ContDiffOn ℝ ∞ (fun a => nativeForwardExtension ((f e)⁻¹.val * (f a).val)) S :=
    nativeForwardExtension_smooth.comp_contDiffOn (contDiff_const.contDiffOn.mul h)
  have hEq : extChartAt IG (f e) ∘ f = fun a => nativeForwardExtension ((f e)⁻¹.val * (f a).val) := by
    rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp,actualSO3Gram_chartAt]
    funext a
    rw [Function.comp_apply,translatedGramChart_apply]
    rfl
  rw [hEq]
  exact (hSmooth e he).contMDiffWithinAt

/-- Intrinsic smoothness in the actual native Gram manifold of SO(3),
not merely smoothness of independently parameterized matrix entries. -/
theorem actualShiftGaugeFrameOnSlice_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    ContMDiffOn IK IG ∞ (actualShiftGaugeFrameOnSlice A B g hr)
      (actualShiftedSliceWindow A B g) :=
  actualSO3_contMDiffOn_of_smoothMatrix _ (actualShiftGaugeFrameOnSlice_matrix_smooth A B g hr)

theorem actualShiftGaugeFrameOnSlice_agrees_at_overlap
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x)
    {q' : NativeCotangent} {hq' : 0 < actualAngularRadiusSquare q'}
    (B' : ActualAngularRadiusRegularChart q' hq') (g' : G)
    (hr' : actualAngularRadiusSquare q' = inner ℝ x x)
    (u : Kl) (hu : u ∈ actualShiftedSliceWindow A B g)
    (u' : ActualAngularRadiusKernel q') (hu' : u' ∈ actualShiftedSliceWindow A B' g')
    (h : actualShiftedSliceInclusion A B g u = actualShiftedSliceInclusion A B' g' u') :
    actualShiftGaugeFrameOnSlice A B g hr u = actualShiftGaugeFrameOnSlice A B' g' hr' u' := by
  rw [actualShiftGaugeFrameOnSlice_exact A B g hr u hu,actualShiftGaugeFrameOnSlice_exact A B' g' hr' u' hu']
  exact congrArg (actualShiftGaugeFrame hx) (Subtype.ext h)

#print axioms actualShiftGaugeFrameOnSlice_exact
#print axioms actualShiftGaugeFrameOnSlice_matrix_smooth
#print axioms actualShiftGaugeFrameOnSlice_smooth
#print axioms actualShiftGaugeFrameOnSlice_agrees_at_overlap

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrameSmooth
