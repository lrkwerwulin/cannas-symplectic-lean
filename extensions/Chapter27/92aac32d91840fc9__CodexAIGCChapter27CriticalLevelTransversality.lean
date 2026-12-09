import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Tangent-space step in Atiyah's induction, as used in Cannas Homework 21.
A regular family of Hamiltonian fields tangent to a symplectic critical
manifold still provides independent differentials on that critical manifold. -/

set_option autoImplicit false
noncomputable section

open Set Function
open scoped BigOperators

namespace CannasHarness.Chapter27CriticalLevelTransversality

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The linear evaluations along an independent family are surjective
on its containing finite-dimensional nondegenerate bilinear space. -/
theorem independent_pairing_surjective [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : Injective B.flip)
    (u : ι → E) (hu : LinearIndependent ℝ u) :
    Surjective (fun x : E ↦ fun i : ι ↦ B (u i) x) := by
  classical
  let f := Fintype.linearCombination ℝ u
  have hf : Injective f := linearIndependent_iff_injective_fintypeLinearCombination.mp hu
  have hdual : Surjective f.dualMap := LinearMap.dualMap_surjective_of_injective hf
  intro t
  let η : Module.Dual ℝ (ι → ℝ) := ∑ i : ι, t i • LinearMap.proj i
  obtain ⟨φ,hφ⟩ := hdual η
  let e : E ≃ₗ[ℝ] Module.Dual ℝ E := B.flip.linearEquivOfInjective hB Subspace.dual_finrank_eq.symm
  let x := e.symm φ
  refine ⟨x,funext (fun i ↦ ?_)⟩
  have hz (i : ι) : η (Pi.single i 1) = t i := by
    classical
    simp only [η,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hfe (i : ι) : f (Pi.single i 1) = u i := by
    simp [f,Fintype.linearCombination_apply]
  have h := DFunLike.congr_fun hφ (Pi.single i 1)
  change φ (f (Pi.single i 1)) = η (Pi.single i 1) at h
  rw [hfe i,hz i] at h
  calc
    B (u i) x = B.flip x (u i) := rfl
    _ = φ (u i) := DFunLike.congr_fun (e.apply_symm_apply φ) (u i)
    _ = t i := h

/-- Apply the pairing argument to the *actual* submodule of tangent
vectors. The input covectors on the ambient vector space are the fixed
Hamiltonian contractions, up to the project sign convention. -/
theorem restricted_differentials_surjective [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : Injective ((ω.compl₁₂ K.subtype K.subtype).flip))
    (u : ι → E) (hu : LinearIndependent ℝ u) (hK : ∀ i, u i ∈ K)
    (D : E →ₗ[ℝ] (ι → ℝ)) (ε : ℝ) (hε : ε ≠ 0)
    (hD : ∀ x i, D x i = ε * ω (u i) x) :
    Surjective (D.comp K.subtype) := by
  let v : ι → K := fun i ↦ ⟨u i,hK i⟩
  have hv : LinearIndependent ℝ v := by
    exact hu.of_comp K.subtype
  have hf := independent_pairing_surjective (ω.compl₁₂ K.subtype K.subtype) hω v hv
  intro y
  obtain ⟨x,hx⟩ := hf fun i ↦ (ε⁻¹ * y i)
  refine ⟨x,funext (fun i ↦ ?_)⟩
  change D x.val i = y i
  rw [hD]
  have hi := congrFun hx i
  change ω (u i) x.val = ε⁻¹ * y i at hi
  rw [hi,← mul_assoc,mul_inv_cancel₀ hε,one_mul]

end CannasHarness.Chapter27CriticalLevelTransversality
