import CannasHarness.Chapter21ActualHW16HermitianOrbitNativeGluing
import CannasHarness.Chapter26ActualUAmbientTangentDerivative

/-! The actual orbit projection into exactly the previously constructed
Hermitian orbit atlas, with a genuinely injective native inclusion differential. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection

open Ch26FullUnitary Ch26SpecialUnitary
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "O[" ξ "]" => (MulAction.orbit G ξ : Type _)
local notation "T[" ξ "]" => (hw16LiftableOrbitVelocities ξ : Type _)
local notation "IO[" ξ "]" => 𝓘(ℝ,T[ξ])
local notation "IU" => 𝓘(ℝ,URealSkew n)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "IH" => 𝓘(ℝ,↥H)

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ Mat))

def actualHermitianOrbitProjection (ξ : H) (A : G) : O[ξ] :=
  ⟨A • ξ, MulAction.mem_orbit_iff.mpr ⟨A,rfl⟩⟩

def orbitHermitianReadout {ξ : H} (y : O[ξ]) : H := y.val

def orbitMatrixReadout {ξ : H} (y : O[ξ]) : Mat := y.val.val

def ambientConjugation (ξ : H) (A : Mat) : Mat := A*ξ.val*Aᴴ

theorem ambientConjugation_smooth (ξ : H) : ContDiff ℝ ∞ (ambientConjugation ξ) := by
  unfold ambientConjugation
  exact (contDiff_id.mul contDiff_const).mul (suRealAdjointCLM (n:=n)).contDiff

theorem actualHermitianOrbitProjection_matrix (ξ : H) (A : G) :
    orbitMatrixReadout (actualHermitianOrbitProjection ξ A) = ambientConjugation ξ A.val :=
  rfl

def orbitHermitianPart : Mat →L[ℝ] ↥H :=
  suHermitianNormalCLM.codRestrict (selfAdjoint.submodule ℝ Mat) (fun A => by
    change star (suHermitianNormalCLM A) = suHermitianNormalCLM A
    rw [Matrix.star_eq_conjTranspose]
    exact uHermitianNormal_selfAdjoint A)

omit [Fintype n] [DecidableEq n] in
theorem orbitHermitianPart_fixes (X : H) : orbitHermitianPart X.val = X := by
  apply Subtype.ext
  exact uHermitianNormal_fixes (hw16SelfAdjoint_matrix_eq X)

theorem orbitHermitianReadout_smooth (ξ : H) :
    ContMDiff IO[ξ] IH ∞ (orbitHermitianReadout : O[ξ] → H) :=
  hw16OrbitNative_inclusion_contMDiff ξ

def ambientOrbitChartRead (ξ : H) (y : O[ξ]) (Z : H) : T[ξ] :=
  (hw16OrbitNativeModelTransport ξ y).symm ((hw16OrbitSelectedPatch ξ y).coordinateInverse Z)

theorem ambientOrbitChartRead_smoothAt (ξ : H) (y : O[ξ]) {Z : H}
    (hZ : Z ∈ (hw16OrbitSelectedPatch ξ y).slice.chart.target) :
    ContDiffAt ℝ ∞ (ambientOrbitChartRead ξ y) Z :=
  (hw16OrbitNativeModelTransport ξ y).symm.contDiff.contDiffAt.comp Z
    ((hw16OrbitSelectedPatch ξ y).coordinateInverse_smooth.contDiffAt
      ((hw16OrbitSelectedPatch ξ y).slice.chart.open_target.mem_nhds hZ))

/-- This is the actual previously verified chart, not a new choice of
orbit topology. The ambient inverse coordinate reads it on every point. -/
theorem orbitChart_eq_ambientRead (ξ : H) (y : O[ξ]) :
    ambientOrbitChartRead ξ y ∘ (orbitHermitianReadout : O[ξ] → H) =
      (hw16OrbitNativeChart ξ y : O[ξ] → T[ξ]) :=
  funext fun z => (hw16OrbitNativeChart_apply ξ y z).symm

theorem actualHermitianOrbitProjection_smooth (ξ : H) :
    ContMDiff IU IO[ξ] ∞ (actualHermitianOrbitProjection ξ) := by
  let p := actualHermitianOrbitProjection ξ
  let C : G → H := orbitHermitianReadout ∘ p
  have hm : ContMDiff IU IM ∞ (orbitMatrixReadout ∘ p) :=
    (ambientConjugation_smooth ξ).contMDiff.comp actualU_matrix_inclusion_smooth
  have hC : ContMDiff IU IH ∞ C := by
    have he : orbitHermitianPart ∘ (orbitMatrixReadout ∘ p) = C :=
      funext fun A => orbitHermitianPart_fixes (C A)
    rw [← he]
    exact orbitHermitianPart.contDiff.contMDiff.comp hm
  intro A
  let y := p A
  let e := hw16OrbitNativeChart ξ y
  have he : e ∈ maximalAtlas IO[ξ] ∞ O[ξ] := chart_mem_maximalAtlas y
  have hy : y ∈ e.source := hw16OrbitNativeChart_source_self ξ y
  have hC' : (y:H) ∈ (hw16OrbitSelectedPatch ξ y).slice.chart.target :=
    (hw16OrbitNativeChart_source_iff ξ y y).mp hy
  have htip : ContMDiffAt IU IO[ξ] ∞ (e ∘ p) A := by
    rw [← orbitChart_eq_ambientRead ξ y,Function.comp_assoc]
    exact (ambientOrbitChartRead_smoothAt ξ y hC').contMDiffAt.comp A hC.contMDiffAt
  have hcontinuous : Continuous p := IsInducing.subtypeVal.continuous_iff.mpr hC.continuous
  have hn : {B | p B ∈ e.source} ∈ 𝓝 A :=
    hcontinuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy)
  have hinv := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy)
  apply (hinv.comp A htip).congr_of_eventuallyEq
  filter_upwards [hn] with B hB
  exact (e.left_inv hB).symm

theorem orbitHermitianReadout_mfderiv_injective (ξ : H) (y : O[ξ]) :
    Injective (mfderiv IO[ξ] IH (orbitHermitianReadout : O[ξ] → H) y) := by
  let e := hw16OrbitNativeChart ξ y
  let j : O[ξ] → H := orbitHermitianReadout
  let c := ambientOrbitChartRead ξ y
  have he : e ∈ maximalAtlas IO[ξ] ∞ O[ξ] := chart_mem_maximalAtlas y
  have hy : y ∈ e.source := hw16OrbitNativeChart_source_self ξ y
  have hC' := (hw16OrbitNativeChart_source_iff ξ y y).mp hy
  have hd : MDifferentiableAt IH IO[ξ] c (j y) :=
    (ambientOrbitChartRead_smoothAt ξ y hC').contMDiffAt.mdifferentiableAt (by simp)
  have hj := (orbitHermitianReadout_smooth ξ y).mdifferentiableAt (by simp)
  have hc : c ∘ j = (e : O[ξ] → T[ξ]) := orbitChart_eq_ambientRead ξ y
  have hEq := mfderiv_comp y hd hj
  rw [hc] at hEq
  letI : IsManifold IO[ξ] 1 O[ξ] := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  have hE : e.MDifferentiable IO[ξ] IO[ξ] :=
    mdifferentiable_of_mem_atlas ⟨y,rfl⟩
  intro v w hvw
  apply hE.mfderiv_injective hy
  rw [hEq]
  exact congrArg (mfderiv IH IO[ξ] c (j y)) hvw

def orbitHermitianToMatrix : H →L[ℝ] Mat := (selfAdjoint.submodule ℝ Mat).subtypeL

theorem orbitMatrixReadout_smooth (ξ : H) :
    ContMDiff IO[ξ] IM ∞ (orbitMatrixReadout : O[ξ] → Mat) :=
  orbitHermitianToMatrix.contDiff.contMDiff.comp (orbitHermitianReadout_smooth ξ)

theorem orbitMatrixReadout_mfderiv_injective (ξ : H) (y : O[ξ]) :
    Injective (mfderiv IO[ξ] IM (orbitMatrixReadout : O[ξ] → Mat) y) := by
  have hj := (orbitHermitianReadout_smooth ξ y).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt IH IM (orbitHermitianToMatrix : H → Mat)
      (orbitHermitianReadout y) := orbitHermitianToMatrix.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have he := mfderiv_comp y hm hj
  rw [orbitHermitianToMatrix.hasFDerivAt.hasMFDerivAt.mfderiv] at he
  change mfderiv IO[ξ] IM (orbitMatrixReadout : O[ξ] → Mat) y = _ at he
  rw [he]
  exact (Subtype.val_injective : Injective (orbitHermitianToMatrix : H → Mat)).comp
    (orbitHermitianReadout_mfderiv_injective ξ y)

#print axioms actualHermitianOrbitProjection_smooth
#print axioms orbitHermitianReadout_mfderiv_injective
#print axioms orbitMatrixReadout_smooth
#print axioms orbitMatrixReadout_mfderiv_injective

end CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
