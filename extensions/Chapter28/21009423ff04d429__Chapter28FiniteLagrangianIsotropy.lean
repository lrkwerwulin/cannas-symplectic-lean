import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# General linear prerequisite for regular toric-orbit isotropy

A finite-order bilinear-form isometry fixing a coisotropic submodule pointwise
is the identity over any characteristic-zero field, in ANY dimension.
In particular this applies to a Lagrangian (self-orthogonal) subspace of a
symplectic vector space. The proof first shows the displacement has image in
that fixed submodule, hence is square-zero, and computes every positive power.

This is a linear auxiliary toward the arbitrary-toric-manifold uniqueness
part of Delzant, NOT a proof that an actual geometric stabilizer satisfies
these hypotheses, and NOT a proof of Delzant classification.
-/
set_option autoImplicit false
namespace CannasHarness.Chapter28FiniteLagrangianIsotropy
open LinearMap

section Ring
variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (L : Submodule K V) (A : V ≃ₗ[K] V)
variable (hB : ∀ x y, B (A x) (A y) = B x y)
variable (hfix : ∀ x ∈ L, A x = x)
include hB hfix

/-- The displacement of an isometry fixing L lies in its native right orthogonal. -/
theorem displacement_mem_orthogonal (x : V) : A x - x ∈ B.orthogonal L := by
  intro l hl
  change B l (A x - x) = 0
  rw [map_sub]
  have h := hB l x
  rw [hfix l hl] at h
  exact sub_eq_zero.mpr h

/-- Coisotropy forces every displacement into the submodule fixed pointwise. -/
theorem displacement_mem (hcois : B.orthogonal L ≤ L) (x : V) : A x - x ∈ L :=
  hcois (displacement_mem_orthogonal B L A hB hfix x)

/-- In particular the displacement itself is fixed. -/
theorem displacement_fixed (hcois : B.orthogonal L ≤ L) (x : V) :
    A (A x - x) = A x - x :=
  hfix _ (displacement_mem B L A hB hfix hcois x)

/-- The actual linear displacement operator has square zero. -/
theorem displacement_square_zero (hcois : B.orthogonal L ≤ L) :
    (A.toLinearMap - LinearMap.id) * (A.toLinearMap - LinearMap.id) = 0 := by
  ext x
  change A (A x - x) - (A x - x) = 0
  exact sub_eq_zero.mpr (displacement_fixed B L A hB hfix hcois x)

/-- No spectral decomposition/basis is assumed: every power is computed exactly. -/
theorem pow_apply_eq_add_nsmul (hcois : B.orthogonal L ≤ L) (m : ℕ) (x : V) :
    (A ^ m) x = x + m • (A x - x) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_nsmul,
        displacement_fixed B L A hB hfix hcois]
      simp only [succ_nsmul]
      abel
end Ring

section Field
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (L : Submodule K V) (A : V ≃ₗ[K] V)

/-- A positive finite-order identity kills the square-zero displacement in char 0. -/
theorem eq_one_of_pow_eq_one
    (hB : ∀ x y, B (A x) (A y) = B x y)
    (hfix : ∀ x ∈ L, A x = x) (hcois : B.orthogonal L ≤ L)
    {m : ℕ} (hm : 0 < m) (hpow : A ^ m = 1) : A = 1 := by
  ext x
  have h := pow_apply_eq_add_nsmul B L A hB hfix hcois m x
  rw [hpow] at h
  change x = x + m • (A x - x) at h
  have hz : m • (A x - x) = 0 := by
    exact (add_left_cancel (show x + m • (A x - x) = x + 0 by simpa using h.symm))
  have hs : (m : K) • (A x - x) = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using hz
  have hmne : (m : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hdiff : A x - x = 0 := (smul_eq_zero.mp hs).resolve_left hmne
  exact sub_eq_zero.mp hdiff

/-- Finite order, pointwise fixation and coisotropy imply identity in any dimension. -/
theorem eq_one_of_isOfFinOrder
    (hB : ∀ x y, B (A x) (A y) = B x y)
    (hfix : ∀ x ∈ L, A x = x) (hcois : B.orthogonal L ≤ L)
    (horder : IsOfFinOrder A) : A = 1 := by
  obtain ⟨m,hm,hpow⟩ := horder.exists_pow_eq_one
  exact eq_one_of_pow_eq_one B L A hB hfix hcois hm hpow

/-- Specialization to a self-orthogonal, e.g. Lagrangian symplectic, submodule. -/
theorem eq_one_of_isOfFinOrder_selfOrthogonal
    (hB : ∀ x y, B (A x) (A y) = B x y)
    (hfix : ∀ x ∈ L, A x = x) (hL : B.orthogonal L = L)
    (horder : IsOfFinOrder A) : A = 1 :=
  eq_one_of_isOfFinOrder B L A hB hfix hL.le horder

/-- On a finite group of form isometries, restriction to a coisotropic submodule
already determines the entire represented linear map. No invariant-L assumption is needed. -/
theorem finite_representation_eq_of_restrict_eq {G : Type*} [Group G] [Finite G]
    (ρ : G →* (V ≃ₗ[K] V))
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hcois : B.orthogonal L ≤ L) {g h : G}
    (hrest : ∀ x ∈ L, ρ g x = ρ h x) : ρ g = ρ h := by
  have hfix : ∀ x ∈ L, ρ (h⁻¹ * g) x = x := by
    intro x hx
    rw [map_mul, LinearEquiv.mul_apply, hrest x hx,
      ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have he := eq_one_of_isOfFinOrder B L (ρ (h⁻¹ * g)) (hB _) hfix hcois
    (ρ.isOfFinOrder (isOfFinOrder_of_finite _))
  rw [map_mul, map_inv] at he
  exact (inv_mul_eq_one.mp he).symm

/-- For a faithful finite-group representation by form isometries, the actual
restriction to ANY coisotropic submodule is still faithful. -/
theorem finite_faithful_restriction_injective {G : Type*} [Group G] [Finite G]
    (ρ : G →* (V ≃ₗ[K] V)) (hfaithful : Function.Injective ρ)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hcois : B.orthogonal L ≤ L) :
    Function.Injective (fun g : G ↦ fun x : L ↦ ρ g x.val) := by
  intro g h heq
  apply hfaithful
  apply finite_representation_eq_of_restrict_eq B L ρ hB hcois
  intro x hx
  exact congrFun heq ⟨x,hx⟩

/-- An actual finite-group linear representation with these properties is trivial. -/
theorem finite_representation_trivial {G : Type*} [Group G] [Finite G]
    (ρ : G →* (V ≃ₗ[K] V))
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hfix : ∀ g, ∀ x ∈ L, ρ g x = x) (hcois : B.orthogonal L ≤ L) :
    ∀ g, ρ g = 1 := by
  intro g
  exact eq_one_of_isOfFinOrder B L (ρ g) (hB g) (hfix g) hcois
    (ρ.isOfFinOrder (isOfFinOrder_of_finite g))

/-- If the representation is faithful, the finite group itself must be trivial. -/
theorem finite_faithful_representation_subsingleton {G : Type*} [Group G] [Finite G]
    (ρ : G →* (V ≃ₗ[K] V)) (hfaithful : Function.Injective ρ)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hfix : ∀ g, ∀ x ∈ L, ρ g x = x) (hcois : B.orthogonal L ≤ L) :
    Subsingleton G := by
  refine ⟨fun g h ↦ hfaithful ?_⟩
  rw [finite_representation_trivial B L ρ hB hfix hcois g,
    finite_representation_trivial B L ρ hB hfix hcois h]
end Field
end CannasHarness.Chapter28FiniteLagrangianIsotropy
