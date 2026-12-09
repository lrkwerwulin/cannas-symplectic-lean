import CannasHarness.CodexAIGCVolume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! §30.1, printed p.192 (p000200:b002): toric Duistermaat–Heckman
normalization in the product action-angle model. Angles are the actual
period-2π additive torus with its Mathlib Haar measure. The base uses
Euclidean Lebesgue measure, and its literal projection is the moment
coordinate. No assertion that an arbitrary global toric Liouville
measure is carried to this model is made here. -/

noncomputable section
set_option autoImplicit false
open scoped ENNReal
open Set MeasureTheory
namespace CannasHarness.Smooth

local instance toricDHPositivePeriod : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The actual angular period lattice, not the probability-normalized torus. -/
abbrev ToricDHAngles (n : ℕ) := Fin n → AddCircle (2 * Real.pi)

/-- Map the half-open angular period cells to the actual periodic torus. -/
theorem toricDH_angleCover_measurePreserving (n : ℕ) :
    MeasurePreserving
      (fun t : Fin n → ℝ => fun i => (t i : AddCircle (2 * Real.pi)))
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))))
      (volume : Measure (ToricDHAngles n)) := by
  rw [volume_pi]
  exact measurePreserving_pi _ _ (fun _ => by simpa only [zero_add] using
    (AddCircle.measurePreserving_mk (2 * Real.pi) 0))

/-- The angular Haar mass is `(2π)^n`. -/
theorem toricDH_angleMass (n : ℕ) :
    (volume : Measure (ToricDHAngles n)) univ = ENNReal.ofReal (2 * Real.pi) ^ n := by
  have h := volume_pi_pi
    (fun _ : Fin n => (univ : Set (AddCircle (2 * Real.pi))))
  simpa only [pi_univ, AddCircle.measure_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using h

/-- Product volume in action-angle coordinates, supported over the given base region. -/
def toricDHProductVolume (n : ℕ) (Δ : Set (RealCoordinates n)) :
    Measure (RealCoordinates n × ToricDHAngles n) :=
  ((volume : Measure (RealCoordinates n)).restrict Δ).prod volume

/-- The DH measure of the actual product model: pushforward by the action projection. -/
def toricDHProductPushforward (n : ℕ) (Δ : Set (RealCoordinates n)) :
    Measure (RealCoordinates n) :=
  Measure.map Prod.fst (toricDHProductVolume n Δ)

/-- The toric DH constant on the base region in the product model. -/
theorem toricDHProductPushforward_eq (n : ℕ) (Δ : Set (RealCoordinates n)) :
    toricDHProductPushforward n Δ =
      (ENNReal.ofReal (2 * Real.pi) ^ n) • (volume : Measure (RealCoordinates n)).restrict Δ := by
  ext s hs
  rw [toricDHProductPushforward, Measure.map_apply measurable_fst hs,
    toricDHProductVolume, Measure.smul_apply]
  have hpre : (Prod.fst ⁻¹' s : Set (RealCoordinates n × ToricDHAngles n)) =
      s ×ˢ (univ : Set (ToricDHAngles n)) := by
    ext x
    simp
  rw [hpre, Measure.prod_prod, toricDH_angleMass]
  exact mul_comm _ _

/-- The Radon–Nikodym density, including the zero extension off the base region. -/
theorem toricDHProductPushforward_withDensity (n : ℕ) {Δ : Set (RealCoordinates n)}
    (hΔ : MeasurableSet Δ) :
    toricDHProductPushforward n Δ =
      (volume : Measure (RealCoordinates n)).withDensity
        (Δ.indicator (fun _ => ENNReal.ofReal (2 * Real.pi) ^ n)) := by
  rw [toricDHProductPushforward_eq, withDensity_indicator hΔ, withDensity_const]

theorem toricDHProductPushforward_rnDeriv (n : ℕ) {Δ : Set (RealCoordinates n)}
    (hΔ : MeasurableSet Δ) :
    (toricDHProductPushforward n Δ).rnDeriv volume =ᵐ[volume]
      Δ.indicator (fun _ => ENNReal.ofReal (2 * Real.pi) ^ n) := by
  rw [toricDHProductPushforward_withDensity n hΔ]
  exact Measure.rnDeriv_withDensity _ (measurable_const.indicator hΔ)

/-- The corresponding total product volume is exactly the normalization factor
times the Euclidean volume of the base. -/
theorem toricDHProductVolume_univ (n : ℕ) (Δ : Set (RealCoordinates n)) :
    toricDHProductVolume n Δ univ =
      (ENNReal.ofReal (2 * Real.pi) ^ n) * volume Δ := by
  have h := congrArg (fun m : Measure (RealCoordinates n) => m univ)
    (toricDHProductPushforward_eq n Δ)
  simpa only [toricDHProductPushforward, Measure.map_apply measurable_fst MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] using h

#print axioms toricDH_angleCover_measurePreserving
#print axioms toricDH_angleMass
#print axioms toricDHProductPushforward_eq
#print axioms toricDHProductPushforward_withDensity
#print axioms toricDHProductPushforward_rnDeriv
#print axioms toricDHProductVolume_univ

end CannasHarness.Smooth
