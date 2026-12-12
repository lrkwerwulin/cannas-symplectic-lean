import CannasHarness.Chapter21ActualHW16HermitianConjugationGenerator

/-! HW16 (3), first clause. The stabilizer is the true subgroup of the unitary
conjugation action. Its ambient identity velocities are exactly the
skew-Hermitian centralizer of the fixed Hermitian matrix. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator
open NormedSpace
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar

def hw16HermitianStabilizer (ξ : H) : Subgroup U :=
  letI := hw16HermitianUnitaryAction (ι := ι)
  MulAction.stabilizer U ξ

private theorem hw16Star_mul_unitary (A : U) : (A : M)ᴴ * (A:M) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact (Unitary.mem_iff.mp A.property).1

private theorem hw16Unitary_mul_star (A : U) : (A:M) * (A:M)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact (Unitary.mem_iff.mp A.property).2

theorem hw16HermitianStabilizer_mem_iff (ξ : H) (A : U) :
    A ∈ hw16HermitianStabilizer ξ ↔ Commute (A : M) (ξ : M) := by
  constructor
  · intro h
    have hfix : hw16UnitaryConjugate A ξ = (ξ:M) :=
      congrArg Subtype.val (show (hw16HermitianUnitaryAction (ι := ι)).smul A ξ = ξ from h)
    change (A:M) * (ξ:M) * (A:M)ᴴ = (ξ:M) at hfix
    change (A:M) * (ξ:M) = (ξ:M) * (A:M)
    calc
      (A:M) * (ξ:M) = ((A:M) * (ξ:M) * (A:M)ᴴ) * (A:M) := by
        rw [Matrix.mul_assoc ((A:M) * (ξ:M)),hw16Star_mul_unitary A,mul_one]
      _ = _ := congrArg (fun B : M => B * (A:M)) hfix
  · intro h
    change (hw16HermitianUnitaryAction (ι := ι)).smul A ξ = ξ
    apply Subtype.ext
    change (A:M) * (ξ:M) * (A:M)ᴴ = (ξ:M)
    rw [h.eq,Matrix.mul_assoc,hw16Unitary_mul_star A,mul_one]

omit [DecidableEq ι] in
theorem hw16HasDerivAt_star {f : ℝ → M} {v : M} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s : ℝ => star (f s)) (star v) t := by
  let L : M →L[ℝ] M := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap
  change HasDerivAt (L ∘ f) (L v) t
  exact L.hasFDerivAt.comp_hasDerivAt t hf

/-- An arbitrary differentiable unitary curve at the identity has a genuinely
skew-Hermitian velocity, by differentiating A* A = 1. -/
theorem hw16UnitaryCurve_velocity_skew (A : ℝ → U) (h0 : A 0 = 1) (X : M)
    (hA : HasDerivAt (fun t : ℝ => (A t : M)) X 0) : Xᴴ = -X := by
  have h0M : (A 0 : M) = 1 := congrArg Subtype.val h0
  have h := (hw16HasDerivAt_star hA).mul hA
  change HasDerivAt (fun t : ℝ => star (A t : M) * (A t : M))
    (star X * (A 0 : M) + star (A 0 : M) * X) 0 at h
  have he : (fun t : ℝ => star (A t : M) * (A t : M)) = fun _ : ℝ => (1 : M) :=
    funext fun t => (Unitary.mem_iff.mp (A t).property).1
  rw [he,h0M,mul_one,star_one,one_mul] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) (1 : M))
  rw [Matrix.star_eq_conjTranspose] at hz
  exact eq_neg_iff_add_eq_zero.mpr hz

/-- Derive the centralizer condition even for curves that fix the base only
on a neighbourhood of zero. -/
theorem hw16UnitaryCurve_stabilizer_velocity_commutes (ξ : H) (A : ℝ → U) (X : M)
    (hA : HasDerivAt (fun t : ℝ => (A t : M)) X 0)
    (hfix : ∀ᶠ t in nhds (0 : ℝ), A t ∈ hw16HermitianStabilizer ξ) :
    Commute X (ξ : M) := by
  have h1 := hA.mul_const (ξ : M)
  have h2 := hA.const_mul (ξ : M)
  have he : (fun t : ℝ => (A t : M) * (ξ:M)) =ᶠ[nhds (0 : ℝ)]
      (fun t : ℝ => (ξ:M) * (A t : M)) :=
    hfix.mono fun t ht => ((hw16HermitianStabilizer_mem_iff ξ (A t)).1 ht).eq
  exact h1.unique (h2.congr_of_eventuallyEq he)

theorem hw16UnitaryExpCurve_smooth (X : M) (hX : Xᴴ = -X) :
    ContDiff ℝ ∞ (fun t : ℝ => (hw16UnitaryExpCurve X hX t : M)) := by
  change ContDiff ℝ ∞ (fun t : ℝ => exp (t • X))
  apply contDiff_iff_contDiffAt.2
  intro t
  have hlin : AnalyticAt ℝ (fun s : ℝ => s • X) t := analyticAt_id.smul analyticAt_const
  have hexp : AnalyticAt ℝ (exp : M → M) (t • X) := NormedSpace.exp_analytic (𝕂 := ℝ) _
  exact (hexp.comp (f := fun s : ℝ => s • X) hlin).contDiffAt

theorem hw16UnitaryExpCurve_mem_stabilizer (ξ : H) (X : M) (hX : Xᴴ = -X)
    (h : Commute X (ξ:M)) (t : ℝ) : hw16UnitaryExpCurve X hX t ∈ hw16HermitianStabilizer ξ :=
  (hw16HermitianStabilizer_mem_iff ξ _).2 (h.smul_left t).exp_left

def hw16HermitianStabilizerVelocitySet (ξ : H) : Set M :=
  {X | ∃ A : ℝ → hw16HermitianStabilizer ξ,
       A 0 = 1 ∧ ContDiff ℝ ∞ (fun t : ℝ => ((A t : U) : M)) ∧
       HasDerivAt (fun t : ℝ => ((A t : U) : M)) X 0}

/-- All and only the printed skew-Hermitian centralizer vectors occur as
identity velocities of globally smooth actual stabilizer curves. -/
theorem homework16_3_actual_stabilizer_identity_velocities (ξ : H) (X : M) :
    X ∈ hw16HermitianStabilizerVelocitySet ξ ↔ Xᴴ = -X ∧ X*(ξ:M)-(ξ:M)*X = 0 := by
  constructor
  · rintro ⟨A,h0,_,hA⟩
    have h0U : (A 0 : U) = 1 := congrArg Subtype.val h0
    refine ⟨hw16UnitaryCurve_velocity_skew (fun t => A t) h0U X hA,sub_eq_zero.mpr ?_⟩
    exact hw16UnitaryCurve_stabilizer_velocity_commutes ξ (fun t => A t) X hA
      (Filter.Eventually.of_forall fun t => (A t).property)
  · rintro ⟨hX,hcomm⟩
    let A : ℝ → hw16HermitianStabilizer ξ := fun t =>
      ⟨hw16UnitaryExpCurve X hX t,hw16UnitaryExpCurve_mem_stabilizer ξ X hX (sub_eq_zero.mp hcomm) t⟩
    exact ⟨A,Subtype.ext (hw16UnitaryExpCurve_zero X hX),
      hw16UnitaryExpCurve_smooth X hX,hw16UnitaryExpCurve_hasDerivAt_zero X hX⟩

theorem hw16StabilizerVelocitySet_eq_omega_radical (ξ : H) (X : M) :
    X ∈ hw16HermitianStabilizerVelocitySet ξ ↔ Xᴴ = -X ∧
      ∀ Y : M, Yᴴ = -Y → hw16OmegaRealForm ξ Y X = 0 := by
  rw [homework16_3_actual_stabilizer_identity_velocities]
  exact and_congr_right fun hX => (homework16_2_skew_hermitian_kernel
    (hw16SelfAdjoint_matrix_eq ξ) hX).symm

theorem hw16HermitianStabilizer_closed (ξ : H) :
    IsClosed (hw16HermitianStabilizer ξ : Set U) := by
  have hc : Continuous (fun A : U => (A:M)) := continuous_subtype_val
  change IsClosed {A : U | A ∈ hw16HermitianStabilizer ξ}
  simp only [hw16HermitianStabilizer_mem_iff]
  exact isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)

omit [DecidableEq ι] in
def hw16HermitianStabilizerTangent (ξ : H) : Submodule ℝ M :=
  skewAdjoint.submodule ℝ M ⊓ LinearMap.ker (hw16AdjointRightLinear ξ)

omit [DecidableEq ι] in
theorem hw16Mem_stabilizer_tangent_iff (ξ : H) (X : M) :
    X ∈ hw16HermitianStabilizerTangent ξ ↔ Xᴴ = -X ∧ X*(ξ:M)-(ξ:M)*X = 0 := by
  change (star X = -X ∧ X*(ξ:M)-(ξ:M)*X = 0) ↔ _
  rw [Matrix.star_eq_conjTranspose]

theorem hw16HermitianStabilizerTangent_actual (ξ : H) (X : M) :
    X ∈ hw16HermitianStabilizerTangent ξ ↔ X ∈ hw16HermitianStabilizerVelocitySet ξ := by
  rw [hw16Mem_stabilizer_tangent_iff,homework16_3_actual_stabilizer_identity_velocities]

omit [DecidableEq ι] in
theorem hw16HermitianStabilizerTangent_commutator_mem (ξ : H) {X Y : M}
    (hX : X ∈ hw16HermitianStabilizerTangent ξ) (hY : Y ∈ hw16HermitianStabilizerTangent ξ) :
    X*Y-Y*X ∈ hw16HermitianStabilizerTangent ξ := by
  rw [hw16Mem_stabilizer_tangent_iff] at hX hY ⊢
  constructor
  · calc
      (X*Y-Y*X)ᴴ = Yᴴ*Xᴴ-Xᴴ*Yᴴ := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
      _ = Y*X-X*Y := by rw [hX.1,hY.1,neg_mul_neg,neg_mul_neg]
      _ = -(X*Y-Y*X) := (neg_sub _ _).symm
  · have hXc : Commute X (ξ:M) := sub_eq_zero.mp hX.2
    have hYc : Commute Y (ξ:M) := sub_eq_zero.mp hY.2
    exact sub_eq_zero.mpr ((hXc.mul_left hYc).sub_left (hYc.mul_left hXc)).eq

#print axioms hw16HermitianStabilizer_closed
#print axioms hw16HermitianStabilizerTangent_actual
#print axioms hw16HermitianStabilizerTangent_commutator_mem
#print axioms hw16HermitianStabilizer_mem_iff
#print axioms hw16UnitaryCurve_velocity_skew
#print axioms hw16UnitaryCurve_stabilizer_velocity_commutes
#print axioms hw16UnitaryExpCurve_smooth
#print axioms hw16UnitaryExpCurve_mem_stabilizer
#print axioms homework16_3_actual_stabilizer_identity_velocities
#print axioms hw16StabilizerVelocitySet_eq_omega_radical
end CannasHarness.Smooth.Ch21HW16
