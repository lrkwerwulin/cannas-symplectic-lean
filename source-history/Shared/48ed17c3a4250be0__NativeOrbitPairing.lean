import CannasHarness.NativeTransverseShear
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.Real.Basic

noncomputable section
open LinearMap (BilinForm)
namespace CannasHarness.NativeOrbitPairing
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def pairing (B : BilinForm ℝ V) (L T : Submodule ℝ V) :
    L →ₗ[ℝ] Module.Dual ℝ T :=
  (B.domRestrict L).compl₂ T.subtype

omit [FiniteDimensional ℝ V] in
theorem pairing_injective (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (L T : Submodule ℝ V) (hc : IsCompl T (B.orthogonal L)) :
    Function.Injective (pairing B L T) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro l hl
  have hl' := LinearMap.mem_ker.mp hl
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change l.val = 0
  apply hB.1
  intro z
  obtain ⟨t,k,ht,hk,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint z
  rw [map_add]
  have ht0 : B l.val t = 0 := LinearMap.congr_fun hl' ⟨t,ht⟩
  have hk0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hk) l.val l.property
  rw [ht0,hk0,add_zero]

theorem pairing_finrank (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (L T : Submodule ℝ V) (hc : IsCompl T (B.orthogonal L)) :
    Module.finrank ℝ L = Module.finrank ℝ (Module.Dual ℝ T) := by
  rw [Subspace.dual_finrank_eq]
  have h₁ := Submodule.finrank_add_eq_of_isCompl hc
  have h₂ := B.finrank_orthogonal hB L
  have h₃ := Submodule.finrank_le L
  omega

/-- The perfect pairing comes from the symplectic form itself, rather than
a choice of an unrelated equivalence of vector spaces. -/
def perfectPairing (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (L T : Submodule ℝ V) (hc : IsCompl T (B.orthogonal L)) :
    L ≃ₗ[ℝ] Module.Dual ℝ T :=
  LinearEquiv.ofInjectiveOfFinrankEq (pairing B L T)
    (pairing_injective B hB L T hc) (pairing_finrank B hB L T hc)

@[simp] theorem perfectPairing_apply (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (L T : Submodule ℝ V) (hc : IsCompl T (B.orthogonal L)) (l : L) (t : T) :
    perfectPairing B hB L T hc l t = B l.val t.val := rfl

open NativeTransverseShear

/-- An arbitrary complement to the symplectic orthogonal of the isotropic orbit
can be corrected to an isotropic complement, without an extra pairing input. -/
theorem exists_isotropic_complement (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (ha : B.IsAlt) (L T : Submodule ℝ V) (hL : L ≤ B.orthogonal L)
    (hc : IsCompl T (B.orthogonal L)) :
    ∃ T' : Submodule ℝ V, IsCompl T' (B.orthogonal L) ∧ T' ≤ B.orthogonal T' := by
  let P := perfectPairing B hB L T hc
  let S := shear B L T P
  refine ⟨S.range, shear_range_isCompl B L T _ P hL hc, ?_⟩
  rintro z ⟨y,rfl⟩
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  rintro _ ⟨x,rfl⟩
  exact shear_isotropic B ha L T hL P (perfectPairing_apply B hB L T hc) x y

end CannasHarness.NativeOrbitPairing
