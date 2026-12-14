import CannasHarness.Chapter22ActualSO3CoadjointAngular
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! §22.1 PDF 142 b001 via §22.4 PDF 145 b009. The genuine
one-parameter exponential now lives in the exact native SO(3)
Gram manifold. Its group tangent and its actual cotangent orbit,
not the previous ambient Phase3 derivative, give the printed X#. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
noncomputable section

open Matrix Function Set NormedSpace
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeExponentialClock
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
open Chapter22ActualSO3CotangentLift (Position Cov NativeCotangent nativeCotangentRotation)
open Chapter22ActualSO3CotangentExterior (nativeCanonicalTwo)
open Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
local instance : ChartedSpace Skew SO3 := actualSO3GramChartedSpace
local notation "IG" => 𝓘(ℝ,Skew)
local instance : IsManifold IG ∞ SO3 := actualSO3Gram_isManifold
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "W" => Position × Cov

private def expAmbient (A : Skew) (t : ℝ) : Mat := exp (t • A.val)

private theorem expAmbient_zero (A : Skew) : expAmbient A 0 = 1 := by
  simp [expAmbient]

private theorem expAmbient_add (A : Skew) (s t : ℝ) :
    expAmbient A (s+t) = expAmbient A s * expAmbient A t := by
  unfold expAmbient
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl A.val).smul_left s).smul_right t)

private theorem ambient_transpose_exp (M : Mat) : (exp M)ᵀ = exp Mᵀ := by
  simp_rw [exp_eq_tsum_rat,transpose_tsum,transpose_smul,transpose_pow]

private theorem expAmbient_orthogonal (A : Skew) (t : ℝ) :
    expAmbient A t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hA := (skewModel_mem_iff A.val).mp A.property
  have hT : (expAmbient A t)ᵀ = expAmbient A (-t) := by
    unfold expAmbient
    rw [ambient_transpose_exp,transpose_smul,hA,smul_neg,neg_smul]
  apply (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
  rw [hT,← expAmbient_add,add_neg_cancel,expAmbient_zero]

private theorem expAmbient_det (A : Skew) (t : ℝ) : (expAmbient A t).det = 1 := by
  have h := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (expAmbient_orthogonal A (t/2))
  have hd := congrArg Matrix.det h
  rw [det_mul,det_transpose,det_one] at hd
  conv_lhs => rw [show t = t/2+t/2 by ring,expAmbient_add,det_mul]
  exact hd

/-- The true clock in the original special orthogonal group. -/
def actualGramExpClock (A : Skew) (t : ℝ) : SO3 :=
  ⟨expAmbient A t, mem_specialOrthogonalGroup_iff.mpr
    ⟨expAmbient_orthogonal A t,expAmbient_det A t⟩⟩

theorem actualGramExpClock_val (A : Skew) (t : ℝ) :
    (actualGramExpClock A t).val = exp (t • A.val) := rfl

@[simp] theorem actualGramExpClock_zero (A : Skew) : actualGramExpClock A 0 = 1 :=
  Subtype.ext (expAmbient_zero A)

theorem actualGramExpClock_add (A : Skew) (s t : ℝ) :
    actualGramExpClock A (s+t) = actualGramExpClock A s * actualGramExpClock A t :=
  Subtype.ext (expAmbient_add A s t)

private theorem expAmbient_smooth (A : Skew) : ContDiff ℝ ∞ (expAmbient A) := by
  have h : ContDiff ℝ ∞ (exp : Mat → Mat) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h.comp (contDiff_id.smul contDiff_const)

private theorem expClock_continuous (A : Skew) : Continuous (actualGramExpClock A) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr (expAmbient_smooth A).continuous

private theorem exactExtendedGramChart (g : SO3) :
    (extChartAt IG g : SO3 → Skew) = translatedGramChart g := by
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp,actualSO3Gram_chartAt]

private theorem expClock_chart (A : Skew) (g : SO3) :
    (extChartAt IG g : SO3 → Skew) ∘ actualGramExpClock A =
      fun t => nativeForwardExtension ((g⁻¹).val * expAmbient A t) := by
  rw [exactExtendedGramChart]
  funext t
  rw [Function.comp_apply,translatedGramChart_apply]
  rfl

/-- Actual all-time smoothness in the installed Gram atlas, obtained
via the exact left-translated original chart, not ambient regularity alone. -/
theorem actualGramExpClock_smooth (A : Skew) :
    ContMDiff IR IG ∞ (actualGramExpClock A) := by
  intro t
  refine contMDiffAt_iff.mpr ⟨(expClock_continuous A).continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,contDiffWithinAt_univ,
    extChartAt_model_space_eq_id,PartialEquiv.refl_symm,PartialEquiv.refl_coe,
    Function.comp_id,expClock_chart]
  exact (nativeForwardExtension_smooth.comp
    (contDiff_const.mul (expAmbient_smooth A))).contDiffAt

private theorem expAmbient_derivative_zero (A : Skew) :
    HasDerivAt (expAmbient A) A.val (0 : ℝ) := by
  have h := hasDerivAt_exp_smul_const A.val (0 : ℝ)
  rw [zero_smul,exp_zero,one_mul] at h
  exact h

theorem actualGramExpClock_hasMFDerivAt_zero (A : Skew) :
    HasMFDerivAt IR IG (actualGramExpClock A) (0 : ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ A) := by
  refine ⟨(expClock_continuous A).continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,extChartAt_model_space_eq_id]
  have he : writtenInExtChartAt IR IG (0 : ℝ) (actualGramExpClock A) =
      nativeForwardExtension ∘ expAmbient A := by
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_symm,
      PartialEquiv.refl_coe,Function.comp_id,expClock_chart,actualGramExpClock_zero,
      inv_one]
    funext t
    change nativeForwardExtension ((1 : Mat) * expAmbient A t) =
      nativeForwardExtension (expAmbient A t)
    rw [one_mul]
  rw [he]
  have hf : HasFDerivAt nativeForwardExtension skewProjection (expAmbient A 0) := by
    rw [expAmbient_zero]
    exact (skewProjection.hasFDerivAt.comp 1 gramPhi_hasFDerivAt_one).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hh := hf.comp_hasDerivAt (0 : ℝ) (expAmbient_derivative_zero A)
  have hs : skewProjection A.val = A :=
    Subtype.ext (skewProjectionAmbient_fixes A.property)
  rw [hs] at hh
  exact hh.hasFDerivAt

/-- X# is now literally the derivative of the genuine exponential
orbit on the same original native cotangent bundle. -/
theorem actualGramExpCotangent_generator (A : Skew) (q : NativeCotangent) :
    (mfderiv IR IT (fun t : ℝ => nativeCotangentRotation (actualGramExpClock A t) q)
      (0 : ℝ) (1 : ℝ) : W) = mfderiv IG IT (actualSO3Orbit q) 1 A := by
  let γ := actualGramExpClock A
  let F := actualSO3Orbit q
  have hg := (actualGramExpClock_hasMFDerivAt_zero A)
  have hf : MDifferentiableAt IG IT F (γ 0) :=
    (actualSO3Orbit_isSmooth q (γ 0)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := γ) (g := F) (0 : ℝ) hf hg.mdifferentiableAt (1 : ℝ)
  rw [hg.mfderiv] at h
  have hA : ContinuousLinearMap.toSpanSingleton ℝ A 1 = A := one_smul ℝ _
  change (mfderiv IR IT (F ∘ γ) (0 : ℝ) (1 : ℝ) : W) =
    mfderiv IG IT F (γ 0) (ContinuousLinearMap.toSpanSingleton ℝ A 1) at h
  rw [hA] at h
  exact h.trans (congrArg (fun x : SO3 => (mfderiv IG IT F x A : W))
    (actualGramExpClock_zero A))

theorem actualGramExpCotangent_Hamilton (A : Skew) (q : NativeCotangent) (v : W) :
    nativeCanonicalTwo q
      ![(mfderiv IR IT (fun t : ℝ => nativeCotangentRotation (actualGramExpClock A t) q)
        (0 : ℝ) (1 : ℝ) : W),v] =
      mfderiv IT IR (fun p : NativeCotangent => actualSO3AngularDual p A) q v := by
  rw [actualGramExpCotangent_generator]
  exact actualSO3AngularDual_Hamilton A q v

#print axioms actualGramExpClock_add
#print axioms actualGramExpClock_smooth
#print axioms actualGramExpClock_hasMFDerivAt_zero
#print axioms actualGramExpCotangent_generator
#print axioms actualGramExpCotangent_Hamilton
end CannasHarness.Chapter22ActualSO3NativeExponentialClock
