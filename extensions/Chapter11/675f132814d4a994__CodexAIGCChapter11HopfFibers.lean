import CannasHarness.CodexAIGCChapter11SphereRotation
import Mathlib.LinearAlgebra.Projectivization.Basic

set_option autoImplicit false
noncomputable section
open Metric Set

namespace CannasHarness.Smooth.Ch11Sphere

variable (n : ℕ)
local notation "A₀" => ReebSphereAmbient n
local notation "S₀" => ReebUnitSphere n

/-- The complex coordinates (x_i+iy_i) of the actual ambient point. -/
def complexCoordinates (p : A₀) : Fin (n + 1) → ℂ :=
  fun i ↦ ⟨p (sphereXIndex n i),p (sphereYIndex n i)⟩

theorem complexCoordinates_injective : Function.Injective (complexCoordinates n) := by
  intro p q h
  let e : (Fin (n + 1) ⊕ Fin (n + 1)) ≃ Fin ((2 * n + 1) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  ext k
  obtain ⟨a,rfl⟩ := e.surjective k
  rcases a with a | a
  · change p (sphereXIndex n a) = q (sphereXIndex n a)
    exact congrArg Complex.re (congrFun h a)
  · change p (sphereYIndex n a) = q (sphereYIndex n a)
    exact congrArg Complex.im (congrFun h a)

theorem complexCoordinates_linearCombination (p : A₀) (a b : ℝ) :
    complexCoordinates n (a • p + b • quarterTurn n p) =
      (⟨a,b⟩ : ℂ) • complexCoordinates n p := by
  funext i
  apply Complex.ext
  · change (a • p + b • quarterTurn n p) (sphereXIndex n i) =
      a * p (sphereXIndex n i) - b * p (sphereYIndex n i)
    simp only [PiLp.add_apply, PiLp.smul_apply, quarterTurn_x, smul_eq_mul]
    ring
  · change (a • p + b • quarterTurn n p) (sphereYIndex n i) =
      a * p (sphereYIndex n i) + b * p (sphereXIndex n i)
    simp only [PiLp.add_apply, PiLp.smul_apply, quarterTurn_y, smul_eq_mul]

private theorem sphereComplex_ne_zero (p : S₀) : complexCoordinates n p.val ≠ 0 := by
  have h0 : complexCoordinates n 0 = 0 := by
    funext i
    apply Complex.ext <;> rfl
  intro h
  rw [← h0] at h
  have hh := complexCoordinates_injective n h
  have hu := mem_sphere_zero_iff_norm.mp p.property
  rw [hh, norm_zero] at hu
  norm_num at hu

/-- The Hopf projection to the actual projectivization of the complex coordinate space. -/
def hopfProjectivization (p : S₀) : Projectivization ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.mk ℂ (complexCoordinates n p.val) (sphereComplex_ne_zero n p)

theorem hopfFiber_eq_projectivization_fiber (p : S₀) :
    hopfFiber n p = (hopfProjectivization n) ⁻¹' {hopfProjectivization n p} := by
  ext q
  change (∃ a b : ℝ, q.val = a • p.val + b • quarterTurn n p.val) ↔
    hopfProjectivization n q = hopfProjectivization n p
  rw [hopfProjectivization, hopfProjectivization,
    Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a,b⟩, ((congrArg (complexCoordinates n) h).trans
      (complexCoordinates_linearCombination n p.val a b)).symm⟩
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨a,b, complexCoordinates_injective n
      (h.symm.trans (complexCoordinates_linearCombination n p.val a b).symm)⟩

/-- Every explicit rotation orbit is a fibre of the Hopf projection.
The projection is used as a map to projective points; no smooth quotient or
principal-bundle statement is claimed. -/
theorem range_rotate_eq_projectivization_fiber (p : S₀) :
    Set.range (fun t ↦ rotate n t p) =
      (hopfProjectivization n) ⁻¹' {hopfProjectivization n p} :=
  (range_rotate_eq_hopfFiber n p).trans (hopfFiber_eq_projectivization_fiber n p)

end CannasHarness.Smooth.Ch11Sphere
