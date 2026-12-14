import CannasHarness.Chapter21ActualHW16CentralizerNativeLieGroup
import CannasHarness.Chapter26ActualUAmbientTangentDerivative
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The genuine Lie-group inclusion differential identifies the full
native identity tangent space of the actual original stabilizer with
the printed same skew-Hermitian centralizer. The Cayley scale is two. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold CannasHarness.Smooth.Ch26FullUnitary
open scoped Matrix Ring Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeStabilizer

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "S[" ξ "]" => (hw16HermitianStabilizer ξ : Type _)
local notation "K[" ξ "]" => (hw16HermitianStabilizerTangent ξ : Type _)
local notation "I[" ξ "]" => 𝓘(ℝ,K[ξ])
local notation "IU" => 𝓘(ℝ,URealSkew n)
local notation "IM" => 𝓘(ℝ,Mat)

attribute [local instance] actualStabilizerAtlas actualStabilizerManifold
  actualHermitianStabilizer_native_lieGroup actualUTranslatedNormalAtlas
  actualUTranslatedNormalManifold actualU_native_lieGroup

def actualStabilizerInclusion (ξ : H) : S[ξ] →* G := (hw16HermitianStabilizer ξ).subtype

theorem actualStabilizerInclusion_smooth (ξ : H) :
    ContMDiff I[ξ] IU ∞ (actualStabilizerInclusion ξ : S[ξ] → G) :=
  actualU_smooth_of_matrix_inclusion (actualStabilizerMatrix_smooth ξ)

theorem stabilizerNativeUnitChart_one (ξ : H) :
    extChartAt I[ξ] (1:S[ξ]) (1:S[ξ]) = 0 :=
  (stabilizerTranslatedCayley_center (1:S[ξ])).2

def stabilizerUnitMatrixRead (ξ : H) (X : K[ξ]) : Mat :=
  stabilizerMatrix ((extChartAt I[ξ] (1:S[ξ])).symm X)

theorem stabilizerUnitMatrixRead_eq (ξ : H) :
    stabilizerUnitMatrixRead ξ = fun X : K[ξ] =>
      stabilizerMatrix ((actualStabilizerIdentityCayley ξ).symm X) := by
  funext X
  change stabilizerMatrix ((stabilizerTranslatedCayley (1:S[ξ])).symm X) = _
  rw [stabilizerTranslatedCayley_symm,one_mul]

theorem stabilizerCayleyIn_as_identity_plus {X : Mat} (hX : IsUnit (1-X)) :
    stabilizerCayleyIn X = 1+(X+X)*(1-X)⁻¹ʳ := by
  calc
    stabilizerCayleyIn X = ((1-X)+(X+X))*(1-X)⁻¹ʳ := by
      unfold stabilizerCayleyIn
      congr 1
      noncomm_ring
    _ = 1+(X+X)*(1-X)⁻¹ʳ := by
      rw [add_mul,Ring.mul_inverse_cancel _ hX]

/-- The inverse chart has the actual derivative 2 times the literal inclusion. -/
theorem stabilizerUnitMatrixRead_hasFDerivAt_zero (ξ : H) :
    HasFDerivAt (stabilizerUnitMatrixRead ξ)
      ((2:ℝ) • (hw16HermitianStabilizerTangent ξ).subtypeL) (0:K[ξ]) := by
  let B : K[ξ] →L[ℝ] Mat := (hw16HermitianStabilizerTangent ξ).subtypeL
  let R : K[ξ] → Mat := fun X => (1-B X)⁻¹ʳ
  have hzero : (0:K[ξ]) ∈ (actualStabilizerIdentityCayley ξ).target :=
    (actualStabilizerIdentityCayley_one ξ).2 ▸
      (actualStabilizerIdentityCayley ξ).map_source (actualStabilizerIdentityCayley_one ξ).1
  have hU : ∀ᶠ X : K[ξ] in 𝓝 0, X ∈ (actualStabilizerIdentityCayley ξ).target :=
    (actualStabilizerIdentityCayley ξ).open_target.mem_nhds hzero
  have hR : DifferentiableAt ℝ R 0 := by
    apply DifferentiableAt.inverse
    · have hs : ContDiffAt ℝ ∞ (fun X : K[ξ] => (1:Mat)-B X) 0 :=
        contDiffAt_const.sub B.contDiff.contDiffAt
      exact hs.differentiableAt (by simp)
    · simp
  have h := ((B.hasFDerivAt.add B.hasFDerivAt).mul' hR.hasFDerivAt).const_add (1:Mat)
  have h' : HasFDerivAt (fun X : K[ξ] => 1+(B X+B X)*R X) ((2:ℝ) • B) 0 := by
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro X
    change (B 0+B 0) * (fderiv ℝ R 0) X + (B X+B X) * R 0 = (2:ℝ) • B X
    simp [R,Ring.inverse_one,two_smul]
  rw [stabilizerUnitMatrixRead_eq]
  apply h'.congr_of_eventuallyEq
  filter_upwards [hU] with X hX
  rw [show stabilizerMatrix ((actualStabilizerIdentityCayley ξ).symm X) =
    stabilizerCayleyIn X.val from stabilizerFromK_val ξ X hX]
  exact stabilizerCayleyIn_as_identity_plus hX

theorem actualStabilizerMatrix_mfderiv_at_one (ξ : H) :
    mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1 =
      (2:ℝ) • (hw16HermitianStabilizerTangent ξ).subtypeL := by
  have hd : MDifferentiableAt I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1 :=
    (actualStabilizerMatrix_smooth ξ 1).mdifferentiableAt (by simp)
  rw [hd.mfderiv,ModelWithCorners.range_eq_univ,fderivWithin_univ,stabilizerNativeUnitChart_one]
  have he : writtenInExtChartAt I[ξ] IM (1:S[ξ]) (stabilizerMatrix : S[ξ] → Mat) =
      stabilizerUnitMatrixRead ξ := by funext X; simp [writtenInExtChartAt,stabilizerUnitMatrixRead]
  rw [he]
  exact (stabilizerUnitMatrixRead_hasFDerivAt_zero ξ).fderiv

def stabilizerSkewInclusion (ξ : H) : K[ξ] →L[ℝ] URealSkew n :=
  (Submodule.inclusion (show hw16HermitianStabilizerTangent ξ ≤ uSkewModel n from
    inf_le_left)).toContinuousLinearMap

theorem actualStabilizerInclusion_mfderiv_at_one (ξ : H) :
    mfderiv I[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1 =
      (2:ℝ) • stabilizerSkewInclusion ξ := by
  let i : S[ξ] → G := actualStabilizerInclusion ξ
  have hi : MDifferentiableAt I[ξ] IU i 1 :=
    (actualStabilizerInclusion_smooth ξ 1).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt IU IM (uNativeMatrixReadout : G → Mat) (i 1) :=
    (actualU_matrix_inclusion_smooth (i 1)).mdifferentiableAt (by simp)
  have hr := mfderiv_comp (1:S[ξ]) hm hi
  change mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1 =
    (mfderiv IU IM (uNativeMatrixReadout : G → Mat) 1).comp (mfderiv I[ξ] IU i 1) at hr
  rw [actualStabilizerMatrix_mfderiv_at_one,uMatrixReadout_mfderiv_at_one] at hr
  change mfderiv I[ξ] IU i 1 = (2:ℝ) • stabilizerSkewInclusion ξ
  apply ContinuousLinearMap.ext
  intro X
  apply Subtype.ext
  exact (congrArg (fun T : K[ξ] →L[ℝ] Mat => T X) hr).symm

theorem actualStabilizerMatrix_mfderiv_range (ξ : H) :
    LinearMap.range (mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1).toLinearMap =
      hw16HermitianStabilizerTangent ξ := by
  rw [actualStabilizerMatrix_mfderiv_at_one]
  ext X
  constructor
  · rintro ⟨Y,rfl⟩
    exact Submodule.smul_mem _ 2 Y.property
  · intro hX
    let Y : K[ξ] := ⟨(1/2:ℝ) • X,Submodule.smul_mem _ (1/2:ℝ) hX⟩
    refine ⟨Y,?_⟩
    change (2:ℝ) • ((1/2:ℝ) • X) = X
    rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

#print axioms actualStabilizerInclusion_smooth
#print axioms stabilizerUnitMatrixRead_hasFDerivAt_zero
#print axioms actualStabilizerMatrix_mfderiv_at_one
#print axioms actualStabilizerInclusion_mfderiv_at_one
#print axioms actualStabilizerMatrix_mfderiv_range

end CannasHarness.Smooth.Ch21HW16.NativeStabilizer
