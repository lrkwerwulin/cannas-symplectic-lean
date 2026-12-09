import CannasHarness.CodexAIGCUnnumbered29QuotientMoment
import CannasHarness.CodexAIGCUnnumbered29Stabilizers

set_option autoImplicit false

noncomputable section
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n d : ℕ}
variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
variable (ht : Function.Surjective (torusProjection v))

/-- At every point of the actual Delzant quotient, the residual stabilizer
is exactly the image of the coordinate torus supported on vanishing coordinates. -/
theorem nativeResidual_stabilizer_iff
    (z : zeroLevel v bounds) (g : Fin n → Circle) :
    ch29ResidualOnClasses v bounds ht g (Quotient.mk _ z) = Quotient.mk _ z ↔
      ∃ a : Fin d → Circle, torusProjection v a = g ∧
        ∀ i, z.1 i ≠ 0 → a i = 1 := by
  constructor
  · intro hg
    let a := (ht g).choose
    have ha : torusProjection v a = g := (ht g).choose_spec
    rw [← ha, ch29ResidualOnClasses_of_lift] at hg
    change Quotient.mk _ (ch29DiagonalOnLevel v bounds a z) = Quotient.mk _ z at hg
    obtain ⟨k, hk, hz⟩ := Quotient.exact hg
    refine ⟨k * a, ?_, (ch29DiagonalAction_eq_self_iff _ _).mp ?_⟩
    · calc
        torusProjection v (k * a) = torusProjection v k * torusProjection v a := by
          funext j
          simp only [torusProjection, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
        _ = g := by rw [hk, ha, one_mul]
    · change diagonalAction k (diagonalAction a z.1) = z.1 at hz
      funext i
      simpa [diagonalAction, mul_assoc] using congrFun hz i
  · rintro ⟨a, rfl, ha⟩
    rw [ch29ResidualOnClasses_of_lift]
    change Quotient.mk _ (ch29DiagonalOnLevel v bounds a z) = Quotient.mk _ z
    apply congrArg (Quotient.mk (ch29KernelOrbitSetoid v bounds))
    exact Subtype.ext ((ch29DiagonalAction_eq_self_iff _ _).mpr ha)

/-- Above a point satisfying every defining inequality strictly,
the stabilizer in the residual torus is trivial. -/
theorem nativeResidual_free_of_strict
    (z : zeroLevel v bounds) (x : Fin n → ℝ)
    (hz : ambientMoment bounds z.1 = dualProjection v x)
    (hx : ∀ i, dualProjection v x i < bounds i)
    (g : Fin n → Circle)
    (hg : ch29ResidualOnClasses v bounds ht g (Quotient.mk _ z) = Quotient.mk _ z) :
    g = 1 := by
  obtain ⟨a, ha, hs⟩ := (nativeResidual_stabilizer_iff v bounds ht z g).mp hg
  have h1 : a = 1 := by
    funext i
    apply hs i
    intro hzero
    exact (ne_of_lt (hx i)) ((ch29Active_iff_zero_of_moment v bounds x z.1 hz i).mpr hzero)
  rw [← ha, h1]
  funext j
  simp [torusProjection]

end CannasHarness.Delzant
