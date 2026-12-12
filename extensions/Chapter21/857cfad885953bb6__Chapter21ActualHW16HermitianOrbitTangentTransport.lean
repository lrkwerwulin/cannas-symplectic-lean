import CannasHarness.Chapter21ActualHW16HermitianOrbitSlice

/-! The same model space can be used at every actual orbit point:
conjugation transports all actual differentiable orbit velocities. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open Filter
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] hw16MatrixFiniteDimensional_real hw16HermitianFiniteDimensional_real
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

def hw16HermitianConjugationLinear (A : U) : H →ₗ[ℝ] H where
  toFun ξ := A • ξ
  map_add' ξ η := by
    apply Subtype.ext
    change (A:M)*((ξ:M)+(η:M))*(A:M)ᴴ =
      (A:M)*(ξ:M)*(A:M)ᴴ + (A:M)*(η:M)*(A:M)ᴴ
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' r ξ := by
    apply Subtype.ext
    change (A:M)*(r • (ξ:M))*(A:M)ᴴ = r • ((A:M)*(ξ:M)*(A:M)ᴴ)
    rw [Matrix.mul_smul,Matrix.smul_mul]

def hw16HermitianConjugationContinuousLinear (A : U) : H →L[ℝ] H :=
  (hw16HermitianConjugationLinear A).toContinuousLinearMap

theorem hw16HermitianConjugationContinuousLinear_apply (A : U) (ξ : H) :
    hw16HermitianConjugationContinuousLinear A ξ = A • ξ := rfl

/-- Actual conjugation preserves the tangent space as characterized by
all differentiable curves in the conjugacy class. -/
theorem hw16ActualOrbitTangent_transport (A : U) (ξ v : H)
    (hv : v ∈ hw16LiftableOrbitVelocities ξ) : A • v ∈ hw16LiftableOrbitVelocities (A • ξ) := by
  obtain ⟨c,h0,hc,hoc⟩ := (hw16ActualHermitianOrbit_tangent_velocity_iff ξ v).1 hv
  let L := hw16HermitianConjugationContinuousLinear A
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hc
  apply (hw16ActualHermitianOrbit_tangent_velocity_iff (A • ξ) (A • v)).2
  refine ⟨L ∘ c,?_,hd,?_⟩
  · change L (c 0) = A • ξ
    rw [h0]
    exact hw16HermitianConjugationContinuousLinear_apply A ξ
  · filter_upwards [hoc] with t ht
    change A • c t ∈ MulAction.orbit U (A • ξ)
    rw [MulAction.orbit_smul]
    obtain ⟨B,hB⟩ := MulAction.mem_orbit_iff.mp ht
    exact ⟨A*B,by change (A*B) • ξ = A • c t; rw [mul_smul,hB]⟩

def hw16ActualOrbitTangent_linearMap (A : U) (ξ η : H) (hA : A • ξ = η) :
    hw16LiftableOrbitVelocities ξ →ₗ[ℝ] hw16LiftableOrbitVelocities η :=
  ((hw16HermitianConjugationLinear A).comp (hw16LiftableOrbitVelocities ξ).subtype).codRestrict
    (hw16LiftableOrbitVelocities η) fun v => by
      rw [←hA]
      exact hw16ActualOrbitTangent_transport A ξ v v.property

theorem hw16ActualOrbitTangent_linearMap_coe (A : U) (ξ η : H) (hA : A • ξ = η)
    (v : hw16LiftableOrbitVelocities ξ) :
    (hw16ActualOrbitTangent_linearMap A ξ η hA v : H) = A • (v:H) := rfl

theorem hw16ActualOrbitTangent_linearMap_bijective (A : U) (ξ η : H) (hA : A • ξ = η) :
    Function.Bijective (hw16ActualOrbitTangent_linearMap A ξ η hA) := by
  constructor
  · intro v w hh
    have h : A • (v:H) = A • (w:H) := congrArg Subtype.val hh
    apply Subtype.ext
    have h' := congrArg (fun z : H => A⁻¹ • z) h
    simpa only [inv_smul_smul] using h'
  · intro w
    have hA' : A⁻¹ • η = ξ := by rw [←hA,inv_smul_smul]
    let v := hw16ActualOrbitTangent_linearMap A⁻¹ η ξ hA' w
    refine ⟨v,Subtype.ext ?_⟩
    change A • A⁻¹ • (w:H) = (w:H)
    exact smul_inv_smul A (w:H)

/-- A continuous linear transport from the fixed tangent model at the base
to the intrinsic tangent model at another member of the same actual orbit. -/
def hw16ActualOrbitTangent_linearEquiv (A : U) (ξ η : H) (hA : A • ξ = η) :
    hw16LiftableOrbitVelocities ξ ≃L[ℝ] hw16LiftableOrbitVelocities η :=
  (LinearEquiv.ofBijective (hw16ActualOrbitTangent_linearMap A ξ η hA)
    (hw16ActualOrbitTangent_linearMap_bijective A ξ η hA)).toContinuousLinearEquiv

theorem hw16ActualOrbitTangent_linearEquiv_coe (A : U) (ξ η : H) (hA : A • ξ = η)
    (v : hw16LiftableOrbitVelocities ξ) :
    (hw16ActualOrbitTangent_linearEquiv A ξ η hA v : H) = A • (v:H) := rfl

#print axioms hw16ActualOrbitTangent_transport
#print axioms hw16ActualOrbitTangent_linearMap_bijective
#print axioms hw16ActualOrbitTangent_linearEquiv
end CannasHarness.Smooth.Ch21HW16
