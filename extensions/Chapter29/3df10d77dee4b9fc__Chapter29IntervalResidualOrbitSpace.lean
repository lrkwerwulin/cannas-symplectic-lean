import CannasHarness.Chapter29IntervalMomentFibers

/-!
# Cannas29.4: the ACTUAL residual orbit space is the interval

The residual orbit relation is defined directly by the actual Circle
action, independently of the moment map. Its quotient has the inherited
quotient topology. The moment induces the canonical homeomorphism to the
ordinary closed real interval, proved using actual fibers and compactness;
neither topology is transported to manufacture the identification.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalResidualOrbitSpace
open CannasHarness.Smooth
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLiteralLevelReduction
open CannasHarness.Chapter29IntervalProjectionRegularity
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalMomentFibers

/-- The actual residual Circle orbit relation, NOT a moment-kernel relation. -/
def residualOrbitSetoid (a b : ℝ) : Setoid (OrbitQuotient a b) where
  r q r := ∃ u : Circle, residualAction u q = r
  iseqv :=
    ⟨fun q ↦ ⟨1,residualAction_one q⟩,
      by
        rintro q r ⟨u,hu⟩
        refine ⟨u⁻¹,?_⟩
        rw [← hu,← residualAction_mul,inv_mul_cancel,residualAction_one],
      by
        rintro q r s ⟨u,hu⟩ ⟨v,hv⟩
        refine ⟨v*u,?_⟩
        rw [residualAction_mul,hu,hv]⟩

/-- Quotient topology inherited from the ACTUAL quotient manifold. -/
abbrev ResidualOrbitSpace (a b : ℝ) := Quotient (residualOrbitSetoid a b)

def residualOrbitProjection (a b : ℝ) : OrbitQuotient a b → ResidualOrbitSpace a b :=
  Quotient.mk (residualOrbitSetoid a b)

theorem moment_mem_interval (a b : ℝ) (q : OrbitQuotient a b) : residualMoment a b q ∈ Icc a b := by
  obtain ⟨p,rfl⟩ := originalProjection_surjective a b q
  exact levelMoment_mem_Icc a b p

/-- The ordinary interval-valued ACTUAL moment, with inherited real topology. -/
def momentToInterval (a b : ℝ) (q : OrbitQuotient a b) : Icc a b :=
  ⟨residualMoment a b q,moment_mem_interval a b q⟩

def orbitMoment (a b : ℝ) : ResidualOrbitSpace a b → Icc a b :=
  Quotient.lift (momentToInterval a b) (by
    rintro q r ⟨u,hu⟩
    apply Subtype.ext
    change residualMoment a b q = residualMoment a b r
    rw [← hu,residualMoment_action])

@[simp] theorem orbitMoment_class (a b : ℝ) (q : OrbitQuotient a b) :
    orbitMoment a b (residualOrbitProjection a b q) = momentToInterval a b q := rfl

theorem orbitMoment_injective (a b : ℝ) : Function.Injective (orbitMoment a b) := by
  intro q r h
  induction q using Quotient.inductionOn with
  | h q =>
    induction r using Quotient.inductionOn with
    | h r =>
      apply Quotient.sound
      have hm := congrArg Subtype.val h
      change residualMoment a b q = residualMoment a b r at hm
      exact (moment_eq_iff_same_orbit q r).mp hm

theorem orbitMoment_surjective {a b : ℝ} (hab : a < b) : Function.Surjective (orbitMoment a b) := by
  intro x
  have hx : x.val ∈ Set.range (residualMoment a b) := by
    rw [residualMoment_range hab]
    exact x.property
  obtain ⟨q,hq⟩ := hx
  exact ⟨residualOrbitProjection a b q,Subtype.ext hq⟩

theorem continuous_momentToInterval {a b : ℝ} (hab : a < b) : Continuous (momentToInterval a b) := by
  letI : Fact (a < b) := ⟨hab⟩
  letI := actualOrbitChartedSpace hab
  letI := actualOrbit_isManifold hab
  exact (residualMoment_contMDiff (a := a) (b := b)).continuous.subtype_mk _

theorem continuous_orbitMoment {a b : ℝ} (hab : a < b) : Continuous (orbitMoment a b) :=
  (continuous_momentToInterval hab).quotient_lift _

/-- Compactness inherited TWICE from the actual compact original zero
level, not assumed for the residual orbit quotient. -/
theorem residualOrbitSpace_compact {a b : ℝ} (hab : a < b) : CompactSpace (ResidualOrbitSpace a b) := by
  letI : CompactSpace (Level a b) := (isCompact_iff_compactSpace).mp (intervalZeroLevel_isCompact hab)
  letI : CompactSpace (OrbitQuotient a b) := Quotient.compactSpace
  exact Quotient.compactSpace

/-- The canonical homeomorphism is INDUCED EXACTLY BY THE ORIGINAL MOMENT.
The source is the actual residual action quotient with its quotient topology;
the target is [a,b] with its usual real subspace topology. -/
def residualOrbitHomeomorph {a b : ℝ} (hab : a < b) : ResidualOrbitSpace a b ≃ₜ Icc a b := by
  letI := residualOrbitSpace_compact hab
  let e : ResidualOrbitSpace a b ≃ Icc a b :=
    Equiv.ofBijective (orbitMoment a b) ⟨orbitMoment_injective a b,orbitMoment_surjective hab⟩
  exact e.toHomeomorphOfContinuousClosed (continuous_orbitMoment hab)
    (continuous_orbitMoment hab).isClosedMap

@[simp] theorem residualOrbitHomeomorph_class {a b : ℝ} (hab : a < b) (q : OrbitQuotient a b) :
    residualOrbitHomeomorph hab (residualOrbitProjection a b q) = momentToInterval a b q := rfl

/-- Exact commutative diagram from the original C² zero-level coordinates. -/
@[simp] theorem residualOrbitHomeomorph_originalLevel {a b : ℝ} (hab : a < b) (p : Level a b) :
    (residualOrbitHomeomorph hab (residualOrbitProjection a b (originalProjection a b p))).val =
      levelMoment a b p := rfl

/-- The ACTUAL interval moment is itself a topological quotient map. -/
theorem momentToInterval_isQuotientMap {a b : ℝ} (hab : a < b) :
    IsQuotientMap (momentToInterval a b) := by
  have hp : IsQuotientMap (residualOrbitProjection a b) := isQuotientMap_quotient_mk'
  have hh := (residualOrbitHomeomorph hab).isQuotientMap.comp hp
  convert! hh using 1

theorem residualOrbitHomeomorph_unique {a b : ℝ} (hab : a < b)
    (e : ResidualOrbitSpace a b ≃ₜ Icc a b)
    (he : ∀ q : OrbitQuotient a b, e (residualOrbitProjection a b q) = momentToInterval a b q) :
    e = residualOrbitHomeomorph hab := by
  ext x
  induction x using Quotient.inductionOn with
  | h q => exact congrArg Subtype.val (he q)

end CannasHarness.Chapter29IntervalResidualOrbitSpace
