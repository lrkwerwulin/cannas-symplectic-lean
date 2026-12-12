import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Isomorphisms

/-! The signed KKS form on the actual subspace of infinitesimal coadjoint
velocities, without assuming a quotient form or tangent-space identification.
For a Lie group one still needs the differential of its actual action and the
orbit/stabilizer geometric tangent theorems to identify this subspace. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CannasHarness.Smooth.Ch22HW17.Kks

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]
local notation "D" => Module.Dual ℝ L

/-- The Cannas sign of the scalar form before taking the quotient. -/
def signedPairing (ξ : D) : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y : L => ξ ⁅X,Y⁆)
    (fun _ _ _ => by simp [add_lie]) (fun _ _ _ => by simp [smul_lie])
    (fun _ _ _ => by simp [lie_add]) (fun _ _ _ => by simp [lie_smul])

@[simp] theorem signedPairing_apply (ξ : D) (X Y : L) :
    signedPairing L ξ X Y = ξ ⁅X,Y⁆ := rfl

theorem signedPairing_skew (ξ : D) (X Y : L) :
    signedPairing L ξ X Y = -signedPairing L ξ Y X := by
  simp only [signedPairing_apply, ← map_neg]
  rw [lie_skew]

/-- The pointwise coadjoint Lie-algebra direction, with
`Xξ(Y) = ξ([Y,X])`. The geometric direction is not assumed. -/
def coadjointVelocityMap (ξ : D) : L →ₗ[ℝ] D := (signedPairing L ξ).flip

@[simp] theorem coadjointVelocityMap_apply (ξ : D) (X Y : L) :
    coadjointVelocityMap L ξ X Y = ξ ⁅Y,X⁆ := rfl

theorem signedPairing_kernel_eq_velocity_kernel (ξ : D) :
    LinearMap.ker (signedPairing L ξ) = LinearMap.ker (coadjointVelocityMap L ξ) := by
  ext X
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    ext Y
    change signedPairing L ξ Y X = 0
    rw [signedPairing_skew L ξ Y X,h]
    simp
  · intro h
    ext Y
    change signedPairing L ξ X Y = 0
    rw [signedPairing_skew L ξ X Y]
    change -(coadjointVelocityMap L ξ X Y) = 0
    rw [h]
    simp

theorem velocity_kernel_closed_under_bracket (ξ : D) {X Y : L}
    (hX : X ∈ LinearMap.ker (coadjointVelocityMap L ξ))
    (hY : Y ∈ LinearMap.ker (coadjointVelocityMap L ξ)) :
    ⁅X,Y⁆ ∈ LinearMap.ker (coadjointVelocityMap L ξ) := by
  rw [LinearMap.mem_ker] at hX hY ⊢
  ext Z
  change ξ ⁅Z,⁅X,Y⁆⁆ = 0
  rw [leibniz_lie, map_add, ← lie_skew X ⁅Z,Y⁆, map_neg]
  change coadjointVelocityMap L ξ Y ⁅Z,X⁆ +
    -(coadjointVelocityMap L ξ X ⁅Z,Y⁆) = 0
  rw [hX,hY]
  simp

private def leftLift (ξ : D) :
    (L ⧸ LinearMap.ker (coadjointVelocityMap L ξ)) →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  (LinearMap.ker (coadjointVelocityMap L ξ)).liftQ (signedPairing L ξ)
    (signedPairing_kernel_eq_velocity_kernel L ξ).symm.le

private theorem leftLift_kernel (ξ : D) :
    LinearMap.ker (coadjointVelocityMap L ξ) ≤ LinearMap.ker (leftLift L ξ).flip := by
  intro Y hY
  rw [LinearMap.mem_ker] at hY ⊢
  ext X
  change ξ ⁅X,Y⁆ = 0
  change coadjointVelocityMap L ξ Y X = 0
  rw [hY]
  rfl

private def quotientPairing (ξ : D) :
    (L ⧸ LinearMap.ker (coadjointVelocityMap L ξ)) →ₗ[ℝ]
      (L ⧸ LinearMap.ker (coadjointVelocityMap L ξ)) →ₗ[ℝ] ℝ :=
  ((LinearMap.ker (coadjointVelocityMap L ξ)).liftQ (leftLift L ξ).flip
    (leftLift_kernel L ξ)).flip

abbrev VelocitySubspace (ξ : D) := LinearMap.range (coadjointVelocityMap L ξ)

def actualVelocity (ξ : D) (X : L) : VelocitySubspace L ξ :=
  ⟨coadjointVelocityMap L ξ X, ⟨X,rfl⟩⟩

theorem actualVelocity_surjective (ξ : D) : Function.Surjective (actualVelocity L ξ) := by
  rintro ⟨v, X, hX⟩
  exact ⟨X,Subtype.ext hX⟩

/-- The first-isomorphism identification, not a choice of generators. -/
def quotientEquivVelocities (ξ : D) :
    (L ⧸ LinearMap.ker (coadjointVelocityMap L ξ)) ≃ₗ[ℝ] VelocitySubspace L ξ :=
  (coadjointVelocityMap L ξ).quotKerEquivRange

@[simp] theorem quotientEquivVelocities_mk (ξ : D) (X : L) :
    quotientEquivVelocities L ξ (Submodule.Quotient.mk X) = actualVelocity L ξ X := by
  apply Subtype.ext
  exact (coadjointVelocityMap L ξ).quotKerEquivRange_apply_mk X

/-- The literal form on the image of the infinitesimal coadjoint map. -/
def form (ξ : D) : VelocitySubspace L ξ →ₗ[ℝ] VelocitySubspace L ξ →ₗ[ℝ] ℝ :=
  let e := (quotientEquivVelocities L ξ).symm.toLinearMap
  ((quotientPairing L ξ).compl₂ e).comp e

@[simp] theorem form_on_generators (ξ : D) (X Y : L) :
    form L ξ (actualVelocity L ξ X) (actualVelocity L ξ Y) = ξ ⁅X,Y⁆ := by
  have h (Z : L) : (quotientEquivVelocities L ξ).symm (actualVelocity L ξ Z) =
      Submodule.Quotient.mk Z := by
    rw [← quotientEquivVelocities_mk L ξ Z,LinearEquiv.symm_apply_apply]
  change
    quotientPairing L ξ ((quotientEquivVelocities L ξ).symm (actualVelocity L ξ X))
      ((quotientEquivVelocities L ξ).symm (actualVelocity L ξ Y)) = _
  rw [h,h]
  rfl

theorem form_alternating (ξ : D) (v : VelocitySubspace L ξ) : form L ξ v v = 0 := by
  obtain ⟨X,rfl⟩ := actualVelocity_surjective L ξ v
  simp

theorem form_nondegenerate (ξ : D) {v : VelocitySubspace L ξ}
    (hv : ∀ w : VelocitySubspace L ξ, form L ξ v w = 0) : v = 0 := by
  obtain ⟨X,rfl⟩ := actualVelocity_surjective L ξ v
  have hX : coadjointVelocityMap L ξ X = 0 := by
    ext Y
    have key := hv (actualVelocity L ξ Y)
    rw [form_on_generators] at key
    change ξ ⁅Y,X⁆ = 0
    rw [← lie_skew Y X,map_neg,key,neg_zero]
  exact Subtype.ext hX

#print axioms signedPairing_kernel_eq_velocity_kernel
#print axioms velocity_kernel_closed_under_bracket
#print axioms quotientEquivVelocities_mk
#print axioms form_on_generators
#print axioms form_alternating
#print axioms form_nondegenerate
end CannasHarness.Smooth.Ch22HW17.Kks
