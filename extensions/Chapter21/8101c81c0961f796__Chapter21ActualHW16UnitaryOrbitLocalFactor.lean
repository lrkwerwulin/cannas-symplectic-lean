import CannasHarness.Chapter21ActualHW16HermitianOrbitVelocityForm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A literal local factorization into transverse skew, stabilizer skew,
and Hermitian exponentials, using the ambient matrix inverse theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open Filter NormedSpace
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "K" => skewAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

omit [DecidableEq ι] in
theorem hw16MatrixFiniteDimensional_real : FiniteDimensional ℝ M := by
  change FiniteDimensional ℝ (ι → ι → ℂ)
  infer_instance

attribute [local instance] hw16MatrixFiniteDimensional_real
omit [DecidableEq ι] in
theorem hw16HermitianFiniteDimensional_real : FiniteDimensional ℝ H :=
  inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ M))
omit [DecidableEq ι] in
theorem hw16SkewFiniteDimensional_real : FiniteDimensional ℝ K :=
  inferInstanceAs (FiniteDimensional ℝ (skewAdjoint.submodule ℝ M))
attribute [local instance] hw16HermitianFiniteDimensional_real hw16SkewFiniteDimensional_real
local instance : ContinuousSMul ℝ K :=
  inferInstanceAs (ContinuousSMul ℝ (skewAdjoint.submodule ℝ M))
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

theorem hw16MatrixExp_contDiff :
    ContDiff ℝ ∞ (exp : M → M) :=
  contDiff_iff_contDiffAt.mpr fun z => (NormedSpace.exp_analytic (𝕂 := ℝ) z).contDiffAt

omit [DecidableEq ι] in
theorem hw16VelocitySection_project (ξ : H) (v : hw16LiftableOrbitVelocities ξ) :
    hw16VelocityToRange ξ (hw16VelocitySection ξ v) = v :=
  LinearMap.congr_fun (Classical.choose_spec ((hw16VelocityToRange ξ).exists_rightInverse_of_surjective
    (hw16HermitianVelocityLinear ξ).range_rangeRestrict)) v

omit [DecidableEq ι] in
def hw16MatrixSliceParam (ξ : H) : M →L[ℝ] hw16LiftableOrbitVelocities ξ :=
  (hw16VelocityToRange ξ).toContinuousLinearMap.comp (skewAdjointPartL ℝ M)

omit [DecidableEq ι] in
def hw16SliceSkewCLM (ξ : H) : hw16LiftableOrbitVelocities ξ →L[ℝ] M :=
  (skewAdjoint.submodule ℝ M).subtypeL.comp (hw16VelocitySection ξ).toContinuousLinearMap

omit [DecidableEq ι] in
def hw16MatrixSliceProjection (ξ : H) : M →L[ℝ] M :=
  (hw16SliceSkewCLM ξ).comp (hw16MatrixSliceParam ξ)

omit [DecidableEq ι] in
def hw16MatrixCentralProjection (ξ : H) : M →L[ℝ] M :=
  (skewAdjoint.submodule ℝ M).subtypeL.comp (skewAdjointPartL ℝ M) - hw16MatrixSliceProjection ξ

omit [DecidableEq ι] in
def hw16MatrixHermitianProjection : M →L[ℝ] M :=
  (selfAdjoint.submodule ℝ M).subtypeL.comp (selfAdjointPartL ℝ M)

omit [DecidableEq ι] in
theorem hw16MatrixSliceProjection_skew (ξ : H) (Z : M) :
    (hw16MatrixSliceProjection ξ Z)ᴴ = -(hw16MatrixSliceProjection ξ Z) :=
  hw16SkewMatrix (hw16VelocitySection ξ (hw16MatrixSliceParam ξ Z))

omit [DecidableEq ι] in
theorem hw16MatrixCentralProjection_mem (ξ : H) (Z : M) :
    hw16MatrixCentralProjection ξ Z ∈ hw16HermitianStabilizerTangent ξ := by
  let k : K := skewAdjointPartL ℝ M Z
  let w : K := k - hw16VelocitySection ξ (hw16VelocityToRange ξ k)
  have hw : hw16VelocityToRange ξ w = 0 := by
    change hw16VelocityToRange ξ (k - hw16VelocitySection ξ (hw16VelocityToRange ξ k)) = 0
    rw [map_sub,hw16VelocitySection_project,sub_self]
  rw [hw16Mem_stabilizer_tangent_iff]
  change (w:M)ᴴ = -(w:M) ∧ (w:M)*(ξ:M)-(ξ:M)*(w:M) = 0
  exact ⟨hw16SkewMatrix w,congrArg (fun v : hw16LiftableOrbitVelocities ξ => ((v:H):M)) hw⟩

omit [DecidableEq ι] in
theorem hw16MatrixProjection_sum (ξ : H) (Z : M) :
    hw16MatrixHermitianProjection Z + hw16MatrixCentralProjection ξ Z +
      hw16MatrixSliceProjection ξ Z = Z := by
  change ((selfAdjointPartL ℝ M Z : H) : M) +
    (((skewAdjointPartL ℝ M Z : K) : M) - hw16MatrixSliceProjection ξ Z) +
      hw16MatrixSliceProjection ξ Z = Z
  rw [add_assoc,sub_add_cancel]
  exact StarModule.selfAdjointPart_add_skewAdjointPart ℝ Z

def hw16TripleExpFactor (ξ : H) (Z : M) : M :=
  exp (hw16MatrixSliceProjection ξ Z) * exp (hw16MatrixCentralProjection ξ Z) *
    exp (hw16MatrixHermitianProjection Z)

theorem hw16TripleExpFactor_zero (ξ : H) : hw16TripleExpFactor ξ 0 = 1 := by
  simp only [hw16TripleExpFactor,map_zero,exp_zero,one_mul]

theorem hw16TripleExpFactor_smooth (ξ : H) : ContDiff ℝ ∞ (hw16TripleExpFactor ξ) :=
  ((hw16MatrixExp_contDiff.comp (hw16MatrixSliceProjection ξ).contDiff).mul
    (hw16MatrixExp_contDiff.comp (hw16MatrixCentralProjection ξ).contDiff)).mul
      (hw16MatrixExp_contDiff.comp (hw16MatrixHermitianProjection (ι := ι)).contDiff)

private theorem hw16HasStrictFDerivAt_expComp_zero (P : M →L[ℝ] M) :
    HasStrictFDerivAt (fun Z : M => exp (P Z)) P 0 := by
  have h : HasStrictFDerivAt (exp : M → M) (1 : M →L[ℝ] M) (P 0) := by
    simpa only [map_zero] using
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M))
  exact (h.comp 0 P.hasStrictFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun Z => rfl)

theorem hw16TripleExpFactor_hasStrictFDerivAt_zero (ξ : H) :
    HasStrictFDerivAt (hw16TripleExpFactor ξ) (1 : M →L[ℝ] M) 0 := by
  let L := hw16MatrixSliceProjection ξ
  let C := hw16MatrixCentralProjection ξ
  let D : M →L[ℝ] M := hw16MatrixHermitianProjection
  have h := ((hw16HasStrictFDerivAt_expComp_zero L).mul' (hw16HasStrictFDerivAt_expComp_zero C)).mul'
    (hw16HasStrictFDerivAt_expComp_zero D)
  change HasStrictFDerivAt (hw16TripleExpFactor ξ) _ (0:M) at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro Z
  simpa only [Pi.mul_apply,map_zero,exp_zero,one_mul,one_smul,MulOpposite.op_one,
    add_apply,one_apply_eq_self,← add_assoc] using hw16MatrixProjection_sum ξ Z

def hw16TripleExpFactor_chart (ξ : H) : OpenPartialHomeomorph M M :=
  (hw16TripleExpFactor_hasStrictFDerivAt_zero ξ).toOpenPartialHomeomorph
    (f' := ContinuousLinearEquiv.refl ℝ M) (hw16TripleExpFactor ξ)

theorem hw16TripleExpFactor_chart_source_zero (ξ : H) :
    0 ∈ (hw16TripleExpFactor_chart ξ).source :=
  (hw16TripleExpFactor_hasStrictFDerivAt_zero ξ).mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℝ M)

theorem hw16TripleExpFactor_chart_target_one (ξ : H) :
    1 ∈ (hw16TripleExpFactor_chart ξ).target := by
  rw [← hw16TripleExpFactor_zero ξ]
  exact (hw16TripleExpFactor_chart ξ).map_source (hw16TripleExpFactor_chart_source_zero ξ)

theorem hw16TripleExpFactor_chart_symm_one (ξ : H) :
    (hw16TripleExpFactor_chart ξ).symm 1 = 0 := by
  have h := (hw16TripleExpFactor_chart ξ).left_inv (hw16TripleExpFactor_chart_source_zero ξ)
  change (hw16TripleExpFactor_chart ξ).symm (hw16TripleExpFactor ξ 0) = 0 at h
  simpa only [hw16TripleExpFactor_zero] using h

/-- The actual exponential has an injective chart around zero. A Hermitian
matrix in a sufficiently small symmetric neighborhood cannot have unitary
exponential unless it is zero. -/
theorem hw16SmallHermitian_exp_unitary_eq_zero :
    ∃ B : Set M, IsOpen B ∧ (0 : M) ∈ B ∧ ∀ Z ∈ B,
      IsSelfAdjoint Z → exp Z ∈ Matrix.unitaryGroup ι ℂ → Z = 0 := by
  let e : OpenPartialHomeomorph M M :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M)).toOpenPartialHomeomorph
      (f' := ContinuousLinearEquiv.refl ℝ M) exp
  have he0 : (0 : M) ∈ e.source :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M)).mem_toOpenPartialHomeomorph_source
      (f' := ContinuousLinearEquiv.refl ℝ M)
  refine ⟨e.source ∩ (fun Z : M => -Z) ⁻¹' e.source,
    e.open_source.inter (e.open_source.preimage continuous_neg),⟨he0,?_⟩,?_⟩
  · simpa only [Set.mem_preimage,neg_zero] using he0
  · intro Z hZ hSelf hU
    have hEq : exp Z = exp (-Z) := by
      have hSS : star (exp Z) = exp Z := hSelf.exp
      have hUn := (Unitary.mem_iff.mp hU).1
      rw [hSS] at hUn
      have hInv : exp (-Z) * exp Z = (1 : M) := by
        rw [← exp_add_of_commute (Commute.refl Z).neg_left,neg_add_cancel,exp_zero]
      calc
        exp Z = (exp (-Z) * exp Z) * exp Z := by rw [hInv,one_mul]
        _ = exp (-Z) := by rw [mul_assoc,hUn,mul_one]
    have hN : Z = -Z := by
      apply e.injOn hZ.1 hZ.2
      change exp Z = exp (-Z)
      exact hEq
    have hAdd : Z + Z = 0 := eq_neg_iff_add_eq_zero.mp hN
    have hsmul : (2 : ℝ) • Z = 0 := by rw [two_smul,hAdd]
    exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero

def hw16OrbitSliceUnitary (ξ : H) (v : hw16LiftableOrbitVelocities ξ) : U :=
  hw16UnitaryExpCurve (hw16SliceSkewCLM ξ v)
    (hw16SkewMatrix (hw16VelocitySection ξ v)) 1

theorem hw16OrbitSliceUnitary_coe (ξ : H) (v : hw16LiftableOrbitVelocities ξ) :
    (hw16OrbitSliceUnitary ξ v : M) = exp (hw16SliceSkewCLM ξ v) := by
  change exp ((1:ℝ) • hw16SliceSkewCLM ξ v) = _
  rw [one_smul]

theorem hw16OrbitSliceUnitary_zero (ξ : H) : hw16OrbitSliceUnitary ξ 0 = 1 := by
  apply Subtype.ext
  rw [hw16OrbitSliceUnitary_coe,map_zero,exp_zero]
  rfl

theorem hw16OrbitSliceUnitary_analytic (ξ : H) :
    ContDiff ℝ ω (fun v => (hw16OrbitSliceUnitary ξ v : M)) := by
  have hExp : ContDiff ℝ ω (exp : M → M) :=
    contDiff_iff_contDiffAt.mpr fun z => (NormedSpace.exp_analytic (𝕂 := ℝ) z).contDiffAt
  have he : (fun v => (hw16OrbitSliceUnitary ξ v : M)) =
      (exp : M → M) ∘ (hw16SliceSkewCLM ξ) :=
    funext (hw16OrbitSliceUnitary_coe ξ)
  rw [he]
  exact hExp.comp (hw16SliceSkewCLM ξ).contDiff

theorem hw16OrbitSliceUnitary_smooth (ξ : H) :
    ContDiff ℝ ∞ (fun v => (hw16OrbitSliceUnitary ξ v : M)) :=
  (hw16OrbitSliceUnitary_analytic ξ).of_le le_top

private theorem hw16TripleExpFactor_apply_unitary_eq (ξ : H) (A : U) (Z : M)
    (hA : hw16TripleExpFactor ξ Z = (A:M))
    (hzero : IsSelfAdjoint (hw16MatrixHermitianProjection Z) →
      exp (hw16MatrixHermitianProjection Z) ∈ Matrix.unitaryGroup ι ℂ →
      hw16MatrixHermitianProjection Z = 0) :
    A • ξ = hw16OrbitSliceUnitary ξ (hw16MatrixSliceParam ξ Z) • ξ := by
  let L := hw16OrbitSliceUnitary ξ (hw16MatrixSliceParam ξ Z)
  let Cx := hw16MatrixCentralProjection ξ Z
  have hc := (hw16Mem_stabilizer_tangent_iff ξ Cx).1 (hw16MatrixCentralProjection_mem ξ Z)
  let B := hw16UnitaryExpCurve Cx hc.1 1
  have hb : B ∈ hw16HermitianStabilizer ξ :=
    hw16UnitaryExpCurve_mem_stabilizer ξ Cx hc.1 (sub_eq_zero.mp hc.2) 1
  have hb' : B • ξ = ξ := hb
  have hbM : (B:M) = exp Cx := by
    change exp ((1:ℝ) • Cx) = _
    rw [one_smul]
  have hfac : ((L*B : U):M) * exp (hw16MatrixHermitianProjection Z) = (A:M) := by
    change (L:M)*(B:M)*exp (hw16MatrixHermitianProjection Z) = (A:M)
    rw [hw16OrbitSliceUnitary_coe, hbM]
    exact hA
  have hinv : (((L*B)⁻¹ : U):M) * ((L*B : U):M) = 1 :=
    congrArg Subtype.val (inv_mul_cancel (L*B))
  have hx : (((L*B)⁻¹*A : U):M) = exp (hw16MatrixHermitianProjection Z) := by
    change (((L*B)⁻¹ : U):M) * (A:M) = _
    rw [← hfac,← mul_assoc,hinv,one_mul]
  have hHerm : IsSelfAdjoint (hw16MatrixHermitianProjection Z) :=
    selfAdjoint.mem_iff.mp (selfAdjointPartL ℝ M Z).property
  have hZero : hw16MatrixHermitianProjection Z = 0 := hzero hHerm
    (hx ▸ (((L*B)⁻¹*A : U)).property)
  rw [hZero,exp_zero,mul_one] at hfac
  have he : A = L*B := Subtype.ext hfac.symm
  rw [he,mul_smul,hb']

/-- Genuine unitary matrices in an open identity neighbourhood have
arbitrarily small transverse parameters, whose exponentials give the
same point of the orbit. No local lift is assumed. -/
theorem hw16ActualUnitary_local_transverse_parameters (ξ : H)
    {N : Set (hw16LiftableOrbitVelocities ξ)} (hN : IsOpen N) (hN0 : 0 ∈ N) :
    ∃ V : Set U, IsOpen V ∧ (1 : U) ∈ V ∧ ∀ A ∈ V,
      ∃ v ∈ N, A • ξ = hw16OrbitSliceUnitary ξ v • ξ := by
  obtain ⟨G,hG,hG0,hShe⟩ := hw16SmallHermitian_exp_unitary_eq_zero (ι := ι)
  let e := hw16TripleExpFactor_chart ξ
  let z : U → M := fun A => e.symm (A:M)
  have hEh : (1:M) ∈ e.target := hw16TripleExpFactor_chart_target_one ξ
  have hZ0 : z 1 = 0 := hw16TripleExpFactor_chart_symm_one ξ
  have cval : Continuous (fun A : U => (A:M)) := continuous_subtype_val
  have cZ : ContinuousAt z (1:U) :=
    (e.continuousAt_symm hEh).comp (f := fun A : U => (A:M)) (x := (1:U)) cval.continuousAt
  have h1 : ∀ᶠ A : U in 𝓝 (1:U), (A:M) ∈ e.target :=
    cval.continuousAt (e.open_target.mem_nhds hEh)
  have h2 : ∀ᶠ A : U in 𝓝 (1:U), hw16MatrixHermitianProjection (z A) ∈ G := by
    have cH := (hw16MatrixHermitianProjection (ι := ι)).continuous.continuousAt.comp cZ
    apply cH
    rw [Function.comp_apply,hZ0,map_zero]
    exact hG.mem_nhds hG0
  have h3 : ∀ᶠ A : U in 𝓝 (1:U), hw16MatrixSliceParam ξ (z A) ∈ N := by
    have cP := (hw16MatrixSliceParam ξ).continuous.continuousAt.comp cZ
    apply cP
    rw [Function.comp_apply,hZ0,map_zero]
    exact hN.mem_nhds hN0
  have h : ∀ᶠ A : U in 𝓝 (1:U), ∃ v ∈ N, A • ξ = hw16OrbitSliceUnitary ξ v • ξ := by
    filter_upwards [h1,h2,h3] with A ht hh hv
    refine ⟨hw16MatrixSliceParam ξ (z A),hv,?_⟩
    have he : hw16TripleExpFactor ξ (z A) = (A:M) := e.right_inv ht
    exact hw16TripleExpFactor_apply_unitary_eq ξ A (z A) he (hShe _ hh)
  obtain ⟨V,hV,hVopen,hV1⟩ := mem_nhds_iff.mp h
  exact ⟨V,hVopen,hV1,fun _ hA => hV hA⟩

#print axioms hw16OrbitSliceUnitary_smooth
#print axioms hw16ActualUnitary_local_transverse_parameters

#print axioms hw16MatrixCentralProjection_mem
#print axioms hw16TripleExpFactor_hasStrictFDerivAt_zero
#print axioms hw16TripleExpFactor_chart_target_one
#print axioms hw16SmallHermitian_exp_unitary_eq_zero
end CannasHarness.Smooth.Ch21HW16
