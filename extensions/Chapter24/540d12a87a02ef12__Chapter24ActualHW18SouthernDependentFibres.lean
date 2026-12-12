import CannasHarness.Chapter24ActualHW18OffAxisDependence

/-! On each true fiber over the punctured southern hemisphere there
are exactly two dependence points, with opposite actual covectors.
At every nonpolar point outside the southern hemisphere there are none. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

def southernCriticalMomentum (z : AxialHeightDomain) : ℝ :=
  (1-z.val^2) / Real.sqrt (-z.val)

theorem southernCriticalMomentum_pos (z : AxialHeightDomain) (hz : z.val < 0) :
    0 < southernCriticalMomentum z :=
  div_pos (axialRadicand_positive z) (Real.sqrt_pos.mpr (neg_pos.mpr hz))

theorem southernCriticalMomentum_balance (z : AxialHeightDomain) (hz : z.val < 0) :
    (southernCriticalMomentum z)^2*z.val+(1-z.val^2)^2=0 := by
  unfold southernCriticalMomentum
  rw [div_pow,Real.sq_sqrt (neg_nonneg.mpr hz.le)]
  field_simp [hz.ne]
  ring

theorem southernCriticalMomentum_slope_iff (z : AxialHeightDomain) (hz : z.val < 0) (j : ℝ) :
    sphericalHeightPotentialSlope j z.val = 0 ↔
      j = southernCriticalMomentum z ∨ j = -southernCriticalMomentum z := by
  have hb := southernCriticalMomentum_balance z hz
  constructor
  · intro hs
    have h := sphericalEquilibriumHeight_balance j z hs
    have hsq : j^2 = (southernCriticalMomentum z)^2 := by
      apply mul_right_cancel₀ hz.ne
      linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · intro h
    have hsq := sq_eq_sq_iff_eq_or_eq_neg.mpr h
    change 1+j^2*z.val/(1-z.val^2)^2 = 0
    rw [hsq]
    field_simp [(axialRadicand_positive z).ne']
    linarith

def actualSouthernPositiveDependencePoint (q : AxialBand) : Phase :=
  actualAxialCovector q (southernCriticalMomentum (bandHeight q)) 0

def actualSouthernNegativeDependencePoint (q : AxialBand) : Phase :=
  actualAxialCovector q (-southernCriticalMomentum (bandHeight q)) 0

theorem actualSouthernDependencePoints_opposite (q : AxialBand) :
    (show DualModel from (actualSouthernNegativeDependencePoint q).snd) =
      -(show DualModel from (actualSouthernPositiveDependencePoint q).snd) := by
  apply ContinuousLinearMap.ext
  intro v
  let w := (meridianFibreCoordinates (bandHeight q))
    (sphereTurnDerivative (bandAzimuth q)⁻¹ (sphereTurn (bandAzimuth q) (bandMeridian (bandHeight q))) v)
  let m := southernCriticalMomentum (bandHeight q)
  change ((-m) / axialRadius (bandHeight q).val)*w.1+0*w.2 =
    -((m / axialRadius (bandHeight q).val)*w.1+0*w.2)
  rw [neg_div]
  ring

theorem actualSouthernDependencePoints_distinct (q : AxialBand) (hq : axialHeight q.val < 0) :
    actualSouthernPositiveDependencePoint q ≠ actualSouthernNegativeDependencePoint q := by
  intro h
  have hh := congrArg nativeAngularMomentum h
  change nativeAngularMomentum (actualAxialCovector q (southernCriticalMomentum (bandHeight q)) 0) =
    nativeAngularMomentum (actualAxialCovector q (-southernCriticalMomentum (bandHeight q)) 0) at hh
  rw [actualAxialCovector_momentum,actualAxialCovector_momentum] at hh
  linarith [southernCriticalMomentum_pos (bandHeight q) hq]

theorem actualSouthernDependencePoints_exact (q : AxialBand) (hq : axialHeight q.val < 0) (p : Phase) :
    (p.proj = q.val ∧ ActualPendulumDifferentialsDependent p) ↔
      p = actualSouthernPositiveDependencePoint q ∨ p = actualSouthernNegativeDependencePoint q := by
  let z := bandHeight q
  let m := southernCriticalMomentum z
  have hz : z.val < 0 := hq
  constructor
  · rintro ⟨hp,hD⟩
    obtain ⟨k,hk⟩ := actualAxialCovector_exhausts q p hp
    have h := (actualAxialCovector_dependence_iff q (nativeAngularMomentum p) k).mp (hk ▸ hD)
    have hJ := (southernCriticalMomentum_slope_iff z hz (nativeAngularMomentum p)).mp h.2
    rcases hJ with hj|hj
    · exact Or.inl (by rw [hk,h.1,hj]; rfl)
    · exact Or.inr (by rw [hk,h.1,hj]; rfl)
  · rintro (rfl|rfl)
    · exact ⟨actualAxialCovector_base q m 0,(actualAxialCovector_dependence_iff q m 0).2
        ⟨rfl,(southernCriticalMomentum_slope_iff z hz m).2 (Or.inl rfl)⟩⟩
    · exact ⟨actualAxialCovector_base q (-m) 0,(actualAxialCovector_dependence_iff q (-m) 0).2
        ⟨rfl,(southernCriticalMomentum_slope_iff z hz (-m)).2 (Or.inr rfl)⟩⟩

theorem actualNoNonpolarDependenceOutsideSouth (q : AxialBand) (hq : 0 ≤ axialHeight q.val)
    (p : Phase) (hp : p.proj = q.val) : ¬ ActualPendulumDifferentialsDependent p := by
  intro h
  obtain ⟨k,hk⟩ := actualAxialCovector_exhausts q p hp
  have hd := (actualAxialCovector_dependence_iff q (nativeAngularMomentum p) k).1 (hk ▸ h)
  exact (not_lt_of_ge hq) (sphericalEquilibriumHeight_is_southern (nativeAngularMomentum p) (bandHeight q) hd.2)

theorem actualNonpolarMomentumDifferential_ne_zero (p : Phase) (hp : horizontal p.proj.val ≠ 0) :
    actualPendulumMomentumDifferential p ≠ 0 := by
  obtain ⟨k,hk⟩ := actualAxialCovector_exhausts ⟨p.proj,hp⟩ p rfl
  exact hk.symm ▸ actualAxialCovector_momentumDifferential_ne_zero ⟨p.proj,hp⟩ (nativeAngularMomentum p) k

#print axioms southernCriticalMomentum_slope_iff
#print axioms actualSouthernDependencePoints_opposite
#print axioms actualSouthernDependencePoints_distinct
#print axioms actualSouthernDependencePoints_exact
#print axioms actualNoNonpolarDependenceOutsideSouth
#print axioms actualNonpolarMomentumDifferential_ne_zero
end CannasHarness.Smooth.Ch24HW18
