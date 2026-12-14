import CannasHarness.Chapter22ActualStableOrbitSphere
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Literal positive-dimensional finite Euclidean specialization, with the two
actual orbit setoids, quotient and subspace topologies and the usual unit sphere. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Metric CannasHarness.Smooth.Ch22Scalar
namespace Ch22OriginalExampleRaw
variable (n : ℕ)
local notation "V" => EuclideanSpace ℂ (Fin (n+1))
local notation "P" => Projectivization ℂ V
local notation "Q" => Quotient (MulAction.orbitRel ℂˣ V)
local notation "π₀" => Quotient.mk (MulAction.orbitRel ℂˣ V)
local notation "S" => (sphere (0 : V) 1)
local notation "π₁" => Quotient.mk (MulAction.orbitRel Circle (sphere (0 : V) 1))

theorem full_orbit_space :
    (∀ x : V, π₀ x = π₀ 0 ↔ x = 0) ∧
    (∀ x y : V, y ≠ 0 → (π₀ x = π₀ y ↔ x ∈ Submodule.span ℂ {y} ∧ x ≠ 0)) ∧
    (∀ U : Set Q, IsOpen U → π₀ 0 ∈ U → U = univ) ∧
    ¬ T2Space Q ∧
    ∃ ι : P → Q, IsOpenEmbedding ι ∧ (∀ x : V, ∀ h : x ≠ 0,
      ι (Projectivization.mk ℂ x h) = π₀ x) ∧ range ι = {π₀ 0}ᶜ ∧
      ∀ U : Set Q, IsOpen U ↔ U = univ ∨ ∃ W : Set P, IsOpen W ∧ U = ι '' W :=
  ⟨orbit_eq_zero_iff,nonzero_orbit_punctured_line,
    fun _ => unstable_open_eq_univ,scalar_orbits_not_T2,stable,stable_openEmbedding,
    stable_mk,stable_range,scalar_orbits_open_iff⟩

theorem unstable_removed :
    T2Space P ∧ T2Space ↥({π₀ 0}ᶜ : Set Q) ∧
    (∃ h : P ≃ₜ ↥({π₀ 0}ᶜ : Set Q), ∀ x : V, ∀ hx : x ≠ 0,
      (h (Projectivization.mk ℂ x hx)).val = π₀ x) ∧
    CompactSpace ↥S ∧
    (∃ f : Quotient (MulAction.orbitRel Circle S) ≃ₜ P,
      ∀ x : S, ∀ hx : x.val ≠ 0, f (π₁ x) = Projectivization.mk ℂ x.val hx) :=
  ⟨projective_T2,deleted_T2,⟨deletedHomeomorph,deletedHomeomorph_mk⟩,
   inferInstance,⟨sphereOrbitHomeomorph,sphereOrbitHomeomorph_mk⟩⟩

#print axioms full_orbit_space
#print axioms unstable_removed
end Ch22OriginalExampleRaw
