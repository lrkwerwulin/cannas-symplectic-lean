import CannasHarness.NativeMomentFiberAnnihilator

noncomputable section
open scoped BigOperators

namespace CannasHarness.NativeDelzant

abbrev StandardMomentKernel {n : ℕ} (z : Fin n → ℂ) :=
  LinearMap.ker (fderiv ℝ standardMoment z).toLinearMap

abbrev ZeroCoordinate {n : ℕ} (z : Fin n → ℂ) := { i : Fin n // z i = 0 }

def momentNormalReadout {n : ℕ} (z : Fin n → ℂ) :
    StandardMomentKernel z →ₗ[ℝ] (ZeroCoordinate z → ℂ) where
  toFun v i := v.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem momentNormalReadout_ker_iff {n : ℕ} {z : Fin n → ℂ}
    (v : StandardMomentKernel z) :
    v ∈ LinearMap.ker (momentNormalReadout z) ↔ actualMomentFiberVelocity z v.val := by
  rw [LinearMap.mem_ker, actualMomentFiberVelocity_iff]
  refine ⟨fun h => ⟨v.property, fun i hi => congrFun h ⟨i, hi⟩⟩, ?_⟩
  intro h
  funext i
  exact h.2 i.val i.property

theorem momentNormalReadout_surjective {n : ℕ} (z : Fin n → ℂ) :
    Function.Surjective (momentNormalReadout z) := by
  classical
  intro b
  let v : Fin n → ℂ := fun i => if h : z i = 0 then b ⟨i, h⟩ else 0
  have hv : v ∈ StandardMomentKernel z := by
    change fderiv ℝ standardMoment z v = 0
    funext i
    rw [fderiv_standardMoment_at_coordinate]
    by_cases h : z i = 0
    · simp [h]
    · simp [v, h]
  refine ⟨⟨v, hv⟩, ?_⟩
  funext i
  change v i.val = b i
  simp [v, i.property]

/-- The ambient annihilator modulo the actual fiber tangent is the
vector space of normal coordinates at the vanishing factors. -/
def momentNormalQuotientEquiv {n : ℕ} (z : Fin n → ℂ) :
    (StandardMomentKernel z ⧸ LinearMap.ker (momentNormalReadout z)) ≃ₗ[ℝ]
      (ZeroCoordinate z → ℂ) :=
  (momentNormalReadout z).quotKerEquivOfSurjective (momentNormalReadout_surjective z)

end CannasHarness.NativeDelzant
