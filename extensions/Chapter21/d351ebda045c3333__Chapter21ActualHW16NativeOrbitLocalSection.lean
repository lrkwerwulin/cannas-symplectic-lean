import CannasHarness.Chapter21ActualHW16NativeOrbitProjection

/-! Native local right inverse of the actual HW16 projection. Reuse the
old matrix-smooth orbit-chart representative, and adjust within the
same stabilizer coset to pass through any prescribed unitary matrix. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection

open Ch26FullUnitary
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "O[" ξ "]" => (MulAction.orbit G ξ : Type _)
local notation "T[" ξ "]" => (hw16LiftableOrbitVelocities ξ : Type _)
local notation "IO[" ξ "]" => 𝓘(ℝ,T[ξ])
local notation "IY" => 𝓘(ℝ,URealSkew n)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "IH" => 𝓘(ℝ,↥H)

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ Mat))

/-- Pointwise form of the Gram-chart corestriction. Global smoothness
outside the specified orbit chart is neither needed nor assumed. -/
private theorem orbitLift_native_smoothAt_of_matrix {ξ : H} {f : O[ξ] → G} {z : O[ξ]}
    (hf : ContMDiffAt IO[ξ] IM ∞ (fun x => (f x).val) z) :
    ContMDiffAt IO[ξ] IY ∞ f z := by
  let g := f z
  let e := uTranslatedNormalChart g
  have he : e ∈ maximalAtlas IY ∞ G := chart_mem_maximalAtlas g
  have hb : f z ∈ e.source := (uTranslatedNormalChart_center g).1
  have hc : ContinuousAt f z :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.continuousAt
  have hn : {y | f y ∈ e.source} ∈ 𝓝 z :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hb)
  let F : Mat → URealSkew n := fun A => uIdentityForwardExtension ((g⁻¹).val * A)
  have hF : ContDiff ℝ ∞ F :=
    uIdentityForwardExtension_smooth.comp (contDiff_const.mul contDiff_id)
  have hamb₀ : ContMDiffAt IM IY ∞ F (f z).val := hF.contDiffAt.contMDiffAt
  have hamb : ContMDiffAt IO[ξ] IY ∞ (fun y => F (f y).val) z :=
    ContMDiffAt.comp (f := fun y : O[ξ] => (f y).val) (g := F) z hamb₀ hf
  have he' : ContMDiffAt IO[ξ] IY ∞ (fun y => e (f y)) z := hamb
  have hinv := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hb)
  apply (hinv.comp z he').congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  exact (e.left_inv hy).symm

def actualOrbitSectionSource (ξ : H) (A : G) : Set O[ξ] :=
  (hw16OrbitNativeChart ξ (actualHermitianOrbitProjection ξ A)).source

theorem actualOrbitSectionSource_open (ξ : H) (A : G) :
    IsOpen (actualOrbitSectionSource ξ A) :=
  (hw16OrbitNativeChart ξ (actualHermitianOrbitProjection ξ A)).open_source

theorem actualOrbitSectionSource_center (ξ : H) (A : G) :
    actualHermitianOrbitProjection ξ A ∈ actualOrbitSectionSource ξ A :=
  hw16OrbitNativeChart_source_self ξ (actualHermitianOrbitProjection ξ A)

def actualOrbitChartUnitaryLift (ξ : H) (A : G) (z : O[ξ]) : G :=
  (hw16OrbitSelectedPatch ξ (actualHermitianOrbitProjection ξ A)).lift z.val

theorem actualOrbitChartUnitaryLift_projects (ξ : H) (A : G) (z : O[ξ])
    (hz : z ∈ actualOrbitSectionSource ξ A) :
    actualOrbitChartUnitaryLift ξ A z • ξ = z.val :=
  (hw16OrbitSelectedPatch ξ (actualHermitianOrbitProjection ξ A)).lift_represents z.val
    ((hw16OrbitNativeChart_source_iff ξ (actualHermitianOrbitProjection ξ A) z).mp hz) z.property

theorem actualOrbitChartUnitaryLift_smoothAt (ξ : H) (A : G) (z : O[ξ])
    (hz : z ∈ actualOrbitSectionSource ξ A) :
    ContMDiffAt IO[ξ] IY ∞ (actualOrbitChartUnitaryLift ξ A) z := by
  let y := actualHermitianOrbitProjection ξ A
  let P := hw16OrbitSelectedPatch ξ y
  have hZ := (hw16OrbitNativeChart_source_iff ξ y z).mp hz
  have hP : ContDiffAt ℝ ∞ (fun X : H => (P.lift X).val) z.val :=
    P.lift_smooth.contDiffAt (P.slice.chart.open_target.mem_nhds hZ)
  apply orbitLift_native_smoothAt_of_matrix
  exact hP.contMDiffAt.comp z (orbitHermitianReadout_smooth ξ).contMDiffAt

def actualOrbitSectionShift (ξ : H) (A : G) : G :=
  (actualOrbitChartUnitaryLift ξ A (actualHermitianOrbitProjection ξ A))⁻¹ * A

theorem actualOrbitSectionShift_in_stabilizer (ξ : H) (A : G) :
    actualOrbitSectionShift ξ A ∈ hw16HermitianStabilizer ξ := by
  let y := actualHermitianOrbitProjection ξ A
  let L := actualOrbitChartUnitaryLift ξ A y
  have hL : L • ξ = A • ξ :=
    actualOrbitChartUnitaryLift_projects ξ A y (actualOrbitSectionSource_center ξ A)
  change (L⁻¹*A) • ξ = ξ
  rw [mul_smul,← hL,← mul_smul,inv_mul_cancel,one_smul]

/-- The actual smooth local section is adjusted by an element of the
actual stabilizer so its value at the original base is the given A. -/
def actualOrbitSectionThrough (ξ : H) (A : G) (z : O[ξ]) : G :=
  actualOrbitChartUnitaryLift ξ A z * actualOrbitSectionShift ξ A

theorem actualOrbitSectionThrough_center (ξ : H) (A : G) :
    actualOrbitSectionThrough ξ A (actualHermitianOrbitProjection ξ A) = A := by
  unfold actualOrbitSectionThrough actualOrbitSectionShift
  rw [← mul_assoc,mul_inv_cancel,one_mul]

theorem actualOrbitSectionThrough_smoothOn (ξ : H) (A : G) :
    ContMDiffOn IO[ξ] IY ∞ (actualOrbitSectionThrough ξ A) (actualOrbitSectionSource ξ A) := by
  intro z hz
  have ho := actualOrbitChartUnitaryLift_smoothAt ξ A z hz
  have hr : ContMDiff IY IY ∞ (fun B : G => B * actualOrbitSectionShift ξ A) :=
    contMDiff_mul_right (I := IY) (n := ∞) (a := actualOrbitSectionShift ξ A)
  exact (hr.contMDiffAt.comp z ho).contMDiffWithinAt

theorem actualOrbitSectionThrough_rightInverseOn (ξ : H) (A : G) :
    RightInvOn (actualOrbitSectionThrough ξ A) (actualHermitianOrbitProjection ξ)
      (actualOrbitSectionSource ξ A) := by
  intro z hz
  have hs : actualOrbitSectionShift ξ A • ξ = ξ :=
    actualOrbitSectionShift_in_stabilizer ξ A
  apply Subtype.ext
  change (actualOrbitChartUnitaryLift ξ A z * actualOrbitSectionShift ξ A) • ξ = z.val
  rw [mul_smul,hs,actualOrbitChartUnitaryLift_projects ξ A z hz]

/-- Split surjectivity of the actual original native derivative, at any
unitary matrix A, with the derivative of the displayed true section. -/
theorem actualOrbitProjection_mfderiv_rightInverse (ξ : H) (A : G) :
    RightInverse
      (fun X : TangentSpace IO[ξ] (actualHermitianOrbitProjection ξ A) =>
        (mfderiv IO[ξ] IY (actualOrbitSectionThrough ξ A) (actualHermitianOrbitProjection ξ A)) X)
      (fun X : TangentSpace IY A => (mfderiv IY IO[ξ] (actualHermitianOrbitProjection ξ) A) X) := by
  let y := actualHermitianOrbitProjection ξ A
  let p := actualHermitianOrbitProjection ξ
  let s := actualOrbitSectionThrough ξ A
  have hy : y ∈ actualOrbitSectionSource ξ A := actualOrbitSectionSource_center ξ A
  have hs := ((actualOrbitSectionThrough_smoothOn ξ A) y hy).contMDiffAt
    ((actualOrbitSectionSource_open ξ A).mem_nhds hy)
  have hp := (actualHermitianOrbitProjection_smooth ξ A).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt IO[ξ] IY s y := hs.mdifferentiableAt (by simp)
  have he : p ∘ s =ᶠ[𝓝 y] id := by
    filter_upwards [(actualOrbitSectionSource_open ξ A).mem_nhds hy] with z hz
    exact actualOrbitSectionThrough_rightInverseOn ξ A hz
  have hD : (show T[ξ] →L[ℝ] T[ξ] from mfderiv IO[ξ] IO[ξ] (p ∘ s) y) =
      ContinuousLinearMap.id ℝ T[ξ] :=
    he.mfderiv_eq.trans (mfderiv_id (I := IO[ξ]) (x := y))
  intro X
  calc
    _ = (mfderiv IO[ξ] IO[ξ] (p ∘ s) y) X :=
      (mfderiv_comp_apply_of_eq y hp hS (actualOrbitSectionThrough_center ξ A) X).symm
    _ = _ := congrArg (fun D : T[ξ] →L[ℝ] T[ξ] => D X) hD

theorem actualOrbitProjection_mfderiv_surjective (ξ : H) (A : G) :
    Surjective (mfderiv IY IO[ξ] (actualHermitianOrbitProjection ξ) A) :=
  HasRightInverse.surjective ⟨_,actualOrbitProjection_mfderiv_rightInverse ξ A⟩

#print axioms actualOrbitChartUnitaryLift_smoothAt
#print axioms actualOrbitSectionShift_in_stabilizer
#print axioms actualOrbitSectionThrough_center
#print axioms actualOrbitSectionThrough_smoothOn
#print axioms actualOrbitSectionThrough_rightInverseOn
#print axioms actualOrbitProjection_mfderiv_rightInverse
#print axioms actualOrbitProjection_mfderiv_surjective

end CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
