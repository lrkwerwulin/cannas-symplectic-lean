import CannasHarness.CodexAIGCUnnumbered28
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected

/-!
# §28.3, printed p. 180: the torus projection and its connected kernel

The torus projection is the existing literal product-of-powers map for the
facet normals. Normalized componentwise exponentiation identifies the image
of the real kernel with its entire torus kernel, using the established
integral splitting to correct a real lift by an actual lattice vector.
The source of the splitting is the same vertex-normal-basis condition as in
the first Claim module; the geometry producing that basis is not proved here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace CannasHarness.Delzant

variable {d n m : ℕ}

/-- The coordinatewise period-one exponential into the literal product of circles. -/
def ch28TorusLift (u : Fin m → ℝ) : Fin m → Circle :=
  fun j ↦ Circle.exp (2 * Real.pi * u j)

theorem ch28TorusLift_continuous :
    Continuous (ch28TorusLift : (Fin m → ℝ) → (Fin m → Circle)) := by
  apply continuous_pi
  intro j
  exact Circle.exp.continuous.comp (continuous_const.mul (continuous_apply j))

theorem ch28TorusLift_surjective :
    Function.Surjective (ch28TorusLift : (Fin m → ℝ) → (Fin m → Circle)) := by
  intro z
  have hp : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨fun j ↦ Complex.arg (z j : ℂ) / (2 * Real.pi), ?_⟩
  ext j : 1
  change Circle.exp (2 * Real.pi * (Complex.arg (z j : ℂ) / (2 * Real.pi))) = z j
  rw [mul_div_cancel₀ _ hp, Circle.exp_arg]

/-- The kernel of normalized exponentiation is exactly the period lattice. -/
theorem ch28TorusLift_eq_one_iff (u : Fin m → ℝ) :
    ch28TorusLift u = 1 ↔ ∃ a : Fin m → ℤ, u = ch28CastVector a := by
  constructor
  · intro h
    have hx : ∀ i : Fin m, ∃ z : ℤ, u i = (z : ℝ) := by
      intro i
      have hi := congrFun h i
      change Circle.exp (2 * Real.pi * u i) = 1 at hi
      obtain ⟨z, hz⟩ := Circle.exp_eq_one.mp hi
      refine ⟨z, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_⟩
      exact hz.trans (mul_comm _ _)
    choose a ha using hx
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩
    ext j : 1
    change Circle.exp (2 * Real.pi * (a j : ℝ)) = 1
    exact Circle.exp_two_pi_mul_int _

/-- The actual torus projection is induced by the real facet-normal matrix. -/
theorem ch28TorusProjection_lift (v : Fin d → Fin n → ℤ) (u : Fin d → ℝ) :
    torusProjection v (ch28TorusLift u) = ch28TorusLift (ch28RealProjection v u) := by
  ext j : 1
  change (∏ i, Circle.exp (2 * Real.pi * u i) ^ v i j) =
    Circle.exp (2 * Real.pi * ((∑ i, u i • (fun k ↦ (v i k : ℝ))) j))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hsum := map_sum Circle.expHom
    (fun i : Fin d ↦ 2 * Real.pi * (u i * (v i j : ℝ))) Finset.univ
  change Circle.exp (∑ i, 2 * Real.pi * (u i * (v i j : ℝ))) =
    (∏ i, Circle.exp (2 * Real.pi * (u i * (v i j : ℝ)))) at hsum
  rw [hsum]
  apply Finset.prod_congr rfl
  intro i _
  rw [show 2 * Real.pi * (u i * (v i j : ℝ)) = (v i j : ℝ) * (2 * Real.pi * u i) by ring,
    Circle.exp_intCast_mul]

/-- Integral correction lifts every torus-kernel point into the real kernel. -/
theorem ch28TorusKernel_eq_image (v : Fin d → Fin n → ℤ)
    (s : (Fin n → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (hs : (ch28LatticeProjection v).comp s = LinearMap.id) :
    {z : Fin d → Circle | torusProjection v z = 1} =
      ch28TorusLift '' (LinearMap.ker (ch28RealProjection v) : Set (Fin d → ℝ)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := ch28TorusLift_surjective z
    have hk : ch28TorusLift (ch28RealProjection v u) = 1 :=
      (ch28TorusProjection_lift v u).symm.trans (congrArg (torusProjection v) hu |>.trans hz)
    obtain ⟨a, ha⟩ := (ch28TorusLift_eq_one_iff _).mp hk
    have hsa : ch28LatticeProjection v (s a) = a := LinearMap.congr_fun hs a
    refine ⟨u - ch28CastVector (s a), ?_, ?_⟩
    · change ch28RealProjection v (u - ch28CastVector (s a)) = 0
      rw [map_sub, ch28RealProjection_cast, hsa, ha, sub_self]
    · have haone := (ch28TorusLift_eq_one_iff (ch28CastVector (s a))).2 ⟨s a, rfl⟩
      rw [← hu]
      ext j : 1
      have hj := congrFun haone j
      change Circle.exp (2 * Real.pi * (ch28CastVector (s a) j)) = 1 at hj
      change Circle.exp (2 * Real.pi * (u j - ch28CastVector (s a) j)) =
        Circle.exp (2 * Real.pi * u j)
      rw [mul_sub, Circle.exp_sub, hj, div_one]
  · rintro ⟨u, hu, rfl⟩
    have hl : ch28RealProjection v u = 0 := hu
    change torusProjection v (ch28TorusLift u) = 1
    rw [ch28TorusProjection_lift, hl]
    exact (ch28TorusLift_eq_one_iff _).2 ⟨0, by funext j; simp [ch28CastVector]⟩

/-- The genuine residual torus map is onto, and its literal kernel is connected,
under the established unimodular-vertex hypothesis. -/
theorem ch28TorusProjection_surjective_connectedKernel (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (h : Ch28VertexNormalBasis v bounds) :
    Function.Surjective (torusProjection v) ∧
      IsConnected {z : Fin d → Circle | torusProjection v z = 1} := by
  constructor
  · intro z
    obtain ⟨x,hx⟩ := ch28TorusLift_surjective z
    obtain ⟨u,hu⟩ := (ch28Projection_surjective_of_vertex v bounds h).2 x
    refine ⟨ch28TorusLift u, ?_⟩
    rw [ch28TorusProjection_lift, hu, hx]
  · obtain ⟨_, _, face, b, _, hb⟩ := h
    rw [ch28TorusKernel_eq_image v (ch28LatticeSection face b)
      (ch28LatticeProjection_comp_section v face b hb)]
    have hc := (LinearMap.ker (ch28RealProjection v)).convex.isConnected
      ⟨0, (LinearMap.ker (ch28RealProjection v)).zero_mem⟩
    exact hc.image _ ch28TorusLift_continuous.continuousOn

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch28TorusKernel_eq_image
#print axioms CannasHarness.Delzant.ch28TorusProjection_surjective_connectedKernel
