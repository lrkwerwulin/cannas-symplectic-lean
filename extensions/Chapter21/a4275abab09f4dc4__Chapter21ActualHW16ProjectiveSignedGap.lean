import CannasHarness.Chapter21ActualHW16ProjectiveSymplecticPullback
import CannasHarness.Chapter21ActualHW16NativeOrbitLocalSection

/-! The forms of HW16(4) live on the same CP and depend on the signed
difference of eigenvalues. The comparison uses the same actual
unitary-column submersion, so no tangent coordinates are identified
across different orbits without proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open Matrix Set Function Filter Topology IsManifold ContinuousAlternatingMap
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.OneOutlierForms
open NativeOrbitProjection Ch26FullUnitary
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "G" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "K" => URealSkew ι
local notation "O[" ξ "]" => (MulAction.orbit G ξ : Type _)
local notation "T[" ξ "]" => (hw16LiftableOrbitVelocities ξ : Type _)
local notation "IO[" ξ "]" => 𝓘(ℝ,T[ξ])
local notation "IU" => 𝓘(ℝ,K)
local notation "V" => ι → ℂ
local notation "P" => Projectivization ℂ V
local notation "F[" i "]" => hw16ProjectiveModel i
local notation "IP[" i "]" => 𝓘(ℝ,F[i])
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
attribute [local instance] hw16ProjectiveAffineChartedSpace hw16ProjectiveAffine_isManifold
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

/-- The literal projective line of the actual unitary column. -/
def actualColumnLine (i₀ : ι) (A : G) : P :=
  Projectivization.mk ℂ (hw16ActualUnitaryColumn A i₀) (hw16ActualUnitaryColumn_ne_zero A i₀)

theorem actualColumnLine_projects (i₀ : ι) (a b : ℝ) (hab : a ≠ b) (A : G) :
    homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab (actualColumnLine i₀ A) =
      actualHermitianOrbitProjection (hw16OneOutlierBase i₀ a b) A := by
  apply Subtype.ext
  change (hw16ProjectiveOneOutlierMap i₀ a b hab (actualColumnLine i₀ A) : H) =
    A • hw16RealDiagonal (hw16OneOutlier i₀ a b)
  rw [actualColumnLine,hw16ProjectiveOneOutlierMap_mk]
  exact (hw16OneOutlier_smul_eq_affineProjection i₀ a b A).symm

theorem actualColumnLine_smooth (i₀ : ι) : ContMDiff IU IP[i₀] ∞ (actualColumnLine i₀) := by
  let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ 1 0 (one_ne_zero : (1:ℝ) ≠ 0)
  let ξ := hw16OneOutlierBase i₀ 1 0
  have he : actualColumnLine i₀ = f.symm ∘ actualHermitianOrbitProjection ξ := by
    funext A
    change actualColumnLine i₀ A = f.symm (actualHermitianOrbitProjection ξ A)
    rw [← actualColumnLine_projects i₀ 1 0 one_ne_zero A]
    exact (f.symm_apply_apply _).symm
  rw [he]
  exact f.symm.contMDiff.comp (actualHermitianOrbitProjection_smooth ξ)

theorem actualColumnLine_surjective (i₀ : ι) : Function.Surjective (actualColumnLine i₀) := by
  intro p
  let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ 1 0 (one_ne_zero : (1:ℝ) ≠ 0)
  obtain ⟨A,hA⟩ := MulAction.mem_orbit_iff.mp (f p).property
  refine ⟨A,f.injective ?_⟩
  exact (actualColumnLine_projects i₀ 1 0 one_ne_zero A).trans (Subtype.ext hA)

theorem actualColumnLine_mfderiv_projection (i₀ : ι) (a b : ℝ) (hab : a ≠ b)
    (A : G) (v : TangentSpace IU A) :
    let ξ := hw16OneOutlierBase i₀ a b
    let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab
    (mfderiv IP[i₀] IO[ξ] f (actualColumnLine i₀ A)) ((mfderiv IU IP[i₀] (actualColumnLine i₀) A) v) =
      (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A) v := by
  let ξ := hw16OneOutlierBase i₀ a b
  let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab
  let l := actualColumnLine i₀
  have he : f ∘ l = actualHermitianOrbitProjection ξ :=
    funext (actualColumnLine_projects i₀ a b hab)
  have hf := (f.contMDiffAt (x := l A)).mdifferentiableAt (by simp)
  have hl := ((actualColumnLine_smooth i₀) A).mdifferentiableAt (by simp)
  change (mfderiv IP[i₀] IO[ξ] f (l A)) ((mfderiv IU IP[i₀] l A) v) =
    (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A) v
  exact (mfderiv_comp_apply A hf hl v).symm.trans
    (congrArg (fun g : G → O[ξ] => (show T[ξ] from (mfderiv IU IO[ξ] g A) v)) he)

theorem actualColumnLine_mfderiv_surjective (i₀ : ι) (A : G) :
    Function.Surjective (mfderiv IU IP[i₀] (actualColumnLine i₀) A) := by
  let ξ := hw16OneOutlierBase i₀ 1 0
  let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ 1 0 (one_ne_zero : (1:ℝ) ≠ 0)
  let l := actualColumnLine i₀
  let T : F[i₀] ≃L[ℝ] T[ξ] := f.mfderivToContinuousLinearEquiv (by simp) (l A)
  intro w
  obtain ⟨u,hu⟩ := actualOrbitProjection_mfderiv_surjective ξ A (T w)
  refine ⟨u,T.injective ?_⟩
  exact (actualColumnLine_mfderiv_projection i₀ 1 0 one_ne_zero A u).trans hu

/-- Pulling any of the new CP forms back along the same actual smooth
column-line map yields the literal original plus-i trace formula. -/
theorem actualColumnLine_pullback_original_trace (i₀ : ι) (a b : ℝ) (hab : a ≠ b)
    (A : G) (X Y : TangentSpace IU (1:G)) :
    let D := mfderiv IU IP[i₀] (actualColumnLine i₀) A
    Form.eval₂ (hw16OneOutlierProjectiveForm i₀ a b hab) (actualColumnLine i₀ A)
      (D (nativeUnitaryLeftTangent A X)) (D (nativeUnitaryLeftTangent A Y)) =
      (Complex.I * Matrix.trace ((((show K from X).val * (show K from Y).val) -
        ((show K from Y).val * (show K from X).val)) * (hw16OneOutlierBase i₀ a b).val)).re := by
  let ξ := hw16OneOutlierBase i₀ a b
  let q := actualHermitianOrbitProjection ξ
  let l := actualColumnLine i₀
  let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab
  let D := mfderiv IU IP[i₀] l A
  let u : TangentSpace IU A := nativeUnitaryLeftTangent A X
  let v : TangentSpace IU A := nativeUnitaryLeftTangent A Y
  let C : F[i₀] →L[ℝ] T[ξ] := mfderiv IP[i₀] IO[ξ] f (l A)
  have hp : f (l A) = q A := actualColumnLine_projects i₀ a b hab A
  have hu : C (D u) = (mfderiv IU IO[ξ] q A) u :=
    actualColumnLine_mfderiv_projection i₀ a b hab A u
  have hv : C (D v) = (mfderiv IU IO[ξ] q A) v :=
    actualColumnLine_mfderiv_projection i₀ a b hab A v
  have he : C ∘ ![D u,D v] = ![C (D u),C (D v)] := by
    funext k
    fin_cases k <;> rfl
  change hw16OrbitNativeChartTwoForm ξ (f (l A)) 0 (C ∘ ![D u,D v]) = _
  rw [hp,he,hu,hv]
  exact actualOrbitNativeTwoForm_signed_pullback ξ A X Y

private theorem oneOutlier_base_linear_in_gap (i₀ : ι) (a b : ℝ) :
    (hw16OneOutlierBase i₀ a b).val =
      (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • (hw16OneOutlierBase i₀ 1 0).val := by
  have h := hw16OneOutlier_smul_eq_affineProjection i₀ a b (1:G)
  have h₁ := hw16OneOutlier_smul_eq_affineProjection i₀ 1 0 (1:G)
  rw [one_smul] at h h₁
  change (hw16RealDiagonal (hw16OneOutlier i₀ a b)).val =
      (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • (hw16RealDiagonal (hw16OneOutlier i₀ 1 0)).val
  rw [h,h₁]
  change (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection (hw16ActualUnitaryColumn (1:G) i₀) =
     (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) •
     (((0:ℝ):ℂ) • (1:M) + ((1-0 : ℝ):ℂ) • hw16RankOneProjection (hw16ActualUnitaryColumn (1:G) i₀))
  -- The two affine matrix expressions simplify because the reference gap is one.
  simp

private theorem complexTrace_commutator_gap (i₀ : ι) (a b : ℝ) (X Y : M) :
    (Complex.I * Matrix.trace ((X*Y-Y*X)*(hw16OneOutlierBase i₀ a b).val)).re =
      (a-b) * (Complex.I * Matrix.trace ((X*Y-Y*X)*(hw16OneOutlierBase i₀ 1 0).val)).re := by
  let C : M := X*Y-Y*X
  have hC : Matrix.trace C = 0 := by
    change Matrix.trace (X*Y-Y*X) = 0
    rw [Matrix.trace_sub,Matrix.trace_mul_comm X Y,sub_self]
  change (Complex.I * Matrix.trace (C*(hw16OneOutlierBase i₀ a b).val)).re = _
  rw [oneOutlier_base_linear_in_gap,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hC,smul_zero,zero_add,smul_eq_mul,
    mul_left_comm Complex.I ((a-b : ℝ):ℂ),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

/-- Exact family comparison at every genuine point and all genuine
tangent pairs of the same projective manifold. A common shift of the
eigenvalues leaves the form unchanged; swapping their order negates it. -/
theorem homework16_4_projectivePair_eval_signedGap (i₀ : ι) (a b : ℝ) (hab : a ≠ b)
    (p : P) (u v : TangentSpace IP[i₀] p) :
    Form.eval₂ (hw16OneOutlierProjectiveForm i₀ a b hab) p u v =
      (a-b) * Form.eval₂ (hw16OneOutlierProjectiveForm i₀ 1 0 one_ne_zero) p u v := by
  obtain ⟨A,rfl⟩ := actualColumnLine_surjective i₀ p
  let D := mfderiv IU IP[i₀] (actualColumnLine i₀) A
  obtain ⟨x,hx⟩ := actualColumnLine_mfderiv_surjective i₀ A u
  obtain ⟨y,hy⟩ := actualColumnLine_mfderiv_surjective i₀ A v
  obtain ⟨X,rfl⟩ := (nativeUnitaryLeftTangent_bijective A).surjective x
  obtain ⟨Y,rfl⟩ := (nativeUnitaryLeftTangent_bijective A).surjective y
  change D (nativeUnitaryLeftTangent A X) = u at hx
  change D (nativeUnitaryLeftTangent A Y) = v at hy
  rw [←hx,←hy,actualColumnLine_pullback_original_trace i₀ a b hab A X Y,
    actualColumnLine_pullback_original_trace i₀ 1 0 one_ne_zero A X Y]
  exact complexTrace_commutator_gap i₀ a b (show K from X).val (show K from Y).val

theorem homework16_4_projectivePair_eq_signedGap (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    hw16OneOutlierProjectiveForm i₀ a b hab =
      (a-b) • hw16OneOutlierProjectiveForm i₀ 1 0 one_ne_zero := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have h : ![v 0,v 1] = v := by funext k; fin_cases k <;> rfl
  rw [←h]
  exact homework16_4_projectivePair_eval_signedGap i₀ a b hab p (v 0) (v 1)

/-- In positive projective dimension the signed gap classifies these
forms on the common CP. There is no pairwise distinction after a
common translation of the printed eigenvalues. -/
theorem homework16_4_projectivePair_eq_iff_signedGap [Nontrivial ι]
    (i₀ : ι) (a b c d : ℝ) (hab : a ≠ b) (hcd : c ≠ d) :
    hw16OneOutlierProjectiveForm i₀ a b hab = hw16OneOutlierProjectiveForm i₀ c d hcd ↔
      a-b = c-d := by
  constructor
  · intro he
    let p := actualColumnLine i₀ (1:G)
    let u₀ : F[i₀] := fun _ => 1
    let u : TangentSpace IP[i₀] p := u₀
    obtain ⟨k,hk⟩ := exists_ne i₀
    have hu : u ≠ 0 := by
      intro h
      exact one_ne_zero (congrArg (fun f : F[i₀] => f ⟨k,hk⟩) h)
    obtain ⟨v,hv⟩ : ∃ v, Form.eval₂ (hw16OneOutlierProjectiveForm i₀ 1 0 one_ne_zero) p u v ≠ 0 := by
      by_contra! h
      exact hu ((homework16_4_projectivePairSymplectic i₀ 1 0 one_ne_zero).isSymplectic.2.2 p u h)
    have h := congrArg (fun B : Form F[i₀] P 2 => Form.eval₂ B p u v) he
    change Form.eval₂ (hw16OneOutlierProjectiveForm i₀ a b hab) p u v =
      Form.eval₂ (hw16OneOutlierProjectiveForm i₀ c d hcd) p u v at h
    rw [homework16_4_projectivePair_eval_signedGap i₀ a b hab,
      homework16_4_projectivePair_eval_signedGap i₀ c d hcd] at h
    exact mul_right_cancel₀ hv h
  · intro h
    rw [homework16_4_projectivePair_eq_signedGap i₀ a b hab,
      homework16_4_projectivePair_eq_signedGap i₀ c d hcd,h]

#print axioms actualColumnLine_projects
#print axioms actualColumnLine_mfderiv_surjective
#print axioms actualColumnLine_pullback_original_trace
#print axioms homework16_4_projectivePair_eval_signedGap
#print axioms homework16_4_projectivePair_eq_signedGap
#print axioms homework16_4_projectivePair_eq_iff_signedGap
end CannasHarness.Smooth.Ch21HW16.OneOutlierForms
