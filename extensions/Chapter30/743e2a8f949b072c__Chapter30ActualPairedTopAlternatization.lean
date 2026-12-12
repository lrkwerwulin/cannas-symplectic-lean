import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Nat.Factorial.Basic

/-! The exterior power is an actual alternating tensor: alternatize
the product of literal two-slot evaluations, with exactly the
usual per-pair factor of two. The additional factorial divides
the volume form in Cannas Definition 30.1, not its square root. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
noncomputable section
open Set Function Module Matrix
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30ActualTopWedge

variable {V J : Type*} [AddCommGroup V] [Module ℝ V]
  [Fintype J] [DecidableEq J]
local notation "Slots" => (J×Bool)

def rawPairedProduct (B : LinearMap.BilinForm ℝ V) (v : Slots→V) : ℝ :=
  ∏ i : J, B (v (i,false)) (v (i,true))

private theorem raw_paired_product_update [DecidableEq Slots] (B : LinearMap.BilinForm ℝ V)
    (v : Slots→V) (i : J) (b : Bool) (x : V) :
    rawPairedProduct B (update v (i,b) x) =
      B ((update v (i,b) x) (i,false)) ((update v (i,b) x) (i,true)) *
        ∏ j ∈ (Finset.univ : Finset J).erase i, B (v (j,false)) (v (j,true)) := by
  unfold rawPairedProduct
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp only [update_of_ne (show (j,false) ≠ (i,b) from fun h => hji (congrArg Prod.fst h)),
    update_of_ne (show (j,true) ≠ (i,b) from fun h => hji (congrArg Prod.fst h))]

/-- A genuine multilinear map, with separate linearity proved in
each of the two slots of every ordered pair. -/
def rawPairedTensor (B : LinearMap.BilinForm ℝ V) :
    MultilinearMap ℝ (fun _ : Slots => V) ℝ where
  toFun := rawPairedProduct B
  map_update_add' := by
    rintro _ v ⟨i,b⟩ x y
    simp only [raw_paired_product_update]
    cases b <;> simp [Function.update, LinearMap.BilinForm.add_right,add_mul]
  map_update_smul' := by
    rintro _ v ⟨i,b⟩ c x
    simp only [raw_paired_product_update]
    cases b <;> simp [Function.update,
      smul_eq_mul,mul_assoc]

@[simp] theorem raw_paired_tensor_apply (B : LinearMap.BilinForm ℝ V) (v : Slots→V) :
    rawPairedTensor B v = ∏ i : J, B (v (i,false)) (v (i,true)) := rfl

/-- Full usual wedge normalization, before the additional division
by n! in the book's symplectic volume. -/
def actualPairedWedgePower (B : LinearMap.BilinForm ℝ V) : V [⋀^Slots]→ₗ[ℝ] ℝ :=
  ((2:ℝ)^(Fintype.card J))⁻¹ • (rawPairedTensor B).alternatization

def actualNormalizedPairedTopWedge (B : LinearMap.BilinForm ℝ V) : V [⋀^Slots]→ₗ[ℝ] ℝ :=
  ((Nat.factorial (Fintype.card J) : ℝ))⁻¹ • actualPairedWedgePower B

theorem actual_normalized_paired_top_wedge_once (B : LinearMap.BilinForm ℝ V) :
    (actualNormalizedPairedTopWedge B : V [⋀^Slots]→ₗ[ℝ] ℝ) =
      (((2:ℝ)^(Fintype.card J)) * (Nat.factorial (Fintype.card J) : ℝ))⁻¹ •
        (rawPairedTensor B).alternatization := by
  simp only [actualNormalizedPairedTopWedge,actualPairedWedgePower,smul_smul,_root_.mul_inv_rev]

theorem actual_normalized_paired_top_wedge_sum (B : LinearMap.BilinForm ℝ V) (v : Slots→V) :
    actualNormalizedPairedTopWedge B v =
      (((2:ℝ)^(Fintype.card J)) * (Nat.factorial (Fintype.card J) : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm Slots, (Equiv.Perm.sign σ) •
          (∏ i : J, B (v (σ (i,false))) (v (σ (i,true)))) := by
  rw [actual_normalized_paired_top_wedge_once]
  simp only [AlternatingMap.smul_apply,smul_eq_mul,MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply,raw_paired_tensor_apply]

/-- The new tensor's exact basis change is the determinant, not an
assumption that the paired slot orientation matches a chart's. -/
theorem actual_normalized_paired_top_wedge_change_basis
    (B : LinearMap.BilinForm ℝ V) (b : Basis Slots ℝ V) (v : Slots→V) :
    actualNormalizedPairedTopWedge B v =
      actualNormalizedPairedTopWedge B b * Matrix.det (b.toMatrix v) := by
  let A : V [⋀^Slots]→ₗ[ℝ] ℝ := actualNormalizedPairedTopWedge B
  have h := congrArg (fun a : V [⋀^Slots]→ₗ[ℝ] ℝ => a v) (A.eq_smul_basis_det b)
  exact h

#print axioms raw_paired_tensor_apply
#print axioms actual_normalized_paired_top_wedge_once
#print axioms actual_normalized_paired_top_wedge_sum
#print axioms actual_normalized_paired_top_wedge_change_basis
end CannasHarness.Smooth.Ch30ActualTopWedge
