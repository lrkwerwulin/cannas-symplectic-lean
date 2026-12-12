import CannasHarness.Chapter30ActualFiniteSymplecticCoverVolume
import Mathlib.Topology.Covering.Quotient

/-! Finite quotient normalization is a genuine change of
multiplicity. The true quotient topology and free finite action give
the covering; the chart symplectic form gives Liouville on each sheet.
These hypotheses do not construct arbitrary orbifold reductions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Function Set MeasureTheory Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

variable {K : Type*} [Group K] [Fintype K]
variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace N] [MulAction K M] [ContinuousConstSMul K M] [IsCancelSMul K M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

theorem actual_finite_free_symplectic_orbit_quotient_liouville_map
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (q : M→N) (hq : ContMDiff IE IE ∞ q) (hP : Form.pullback q v.form=w.form)
    (hQ : IsQuotientMap q)
    (hOrbits : ∀ {x y : M}, q x=q y ↔ x∈MulAction.orbit K y) :
    Measure.map q η.measure=(Fintype.card K:ℝ≥0∞) • ν.measure := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ES M
  have hCover : IsQuotientCoveringMap q K :=
    hQ.isQuotientCoveringMap_of_properlyDiscontinuousSMul hOrbits
  refine actual_finite_symplectic_cover_liouville_map_eq
    w v η ν q hq hP hCover.isCoveringMap (Fintype.card K) ?_
  intro x
  obtain ⟨y,hy⟩ := hCover.surjective x
  exact ⟨(hCover.fiberEquivGroup (⟨y,hy⟩ : q ⁻¹' {x})).trans (Fintype.equivFin K)⟩

/-- A density law on a true finite symplectic presentation of an
original moment window descends with the exact reciprocal of the
cardinality of the group. It is not legitimate to use the unweighted
cover density as the quotient density. Applies also to infinite
measure values, without a finite-integral assumption. -/
theorem actual_finite_symplectic_quotient_DH_density_div_card
    {F : Type*} [MeasurableSpace F]
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (q : M→N) (hq : ContMDiff IE IE ∞ q) (hP : Form.pullback q v.form=w.form)
    (hQ : IsQuotientMap q)
    (hOrbits : ∀ {x y : M}, q x=q y ↔ x∈MulAction.orbit K y)
    (μ : N→F) (hμ : Measurable μ)
    (κ : Measure F) (U : Set F) (r : F→ℝ≥0∞)
    (hLaw : (duistermaatHeckmanMeasure η (μ ∘ q)).restrict U=(κ.restrict U).withDensity r) :
    (duistermaatHeckmanMeasure ν μ).restrict U=
      (κ.restrict U).withDensity (fun t => r t/(Fintype.card K:ℝ≥0∞)) := by
  change (Measure.map (μ ∘ q) η.measure).restrict U=_ at hLaw
  change (Measure.map μ ν.measure).restrict U=_
  let d : ℝ≥0∞ := Fintype.card K
  have hd0 : d≠0 := by simp [d, Fintype.card_ne_zero]
  have hdT : d≠⊤ := by simp [d]
  have hM := actual_finite_free_symplectic_orbit_quotient_liouville_map
    w v η ν q hq hP hQ hOrbits
  rw [←Measure.map_map hμ hq.continuous.measurable,hM,Measure.map_smul,Measure.restrict_smul] at hLaw
  change d • (Measure.map μ ν.measure).restrict U=(κ.restrict U).withDensity r at hLaw
  have hExact : (Measure.map μ ν.measure).restrict U=
      d⁻¹ • (κ.restrict U).withDensity r := by
    rw [←hLaw,smul_smul,ENNReal.inv_mul_cancel hd0 hdT,one_smul]
  rw [hExact,←withDensity_smul' (μ:=κ.restrict U) d⁻¹ r (ENNReal.inv_ne_top.2 hd0)]
  congr 1
  funext t
  change d⁻¹ * r t=r t/d
  rw [div_eq_mul_inv,mul_comm]

#print axioms actual_finite_free_symplectic_orbit_quotient_liouville_map
#print axioms actual_finite_symplectic_quotient_DH_density_div_card
end CannasHarness.Smooth.Ch30FiniteCoverVolume
