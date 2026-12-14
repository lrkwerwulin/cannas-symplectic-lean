import CannasHarness.Chapter30ActualLatticeCircleCriticalHeights
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The critical VALUES of the original moment map lie in a
countable union of proper affine hyperplanes in the actual full
native Lie dual. This is not a null assertion about critical
source points, and no effectivity or properness is used here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30CriticalTarget
open Ch27ClosedLiftLattice Ch30FiniteCyclicNull Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,TD)
local instance originalTargetWallStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace K

def actualMomentCriticalValueSet (μ : M→TD) : Set TD :=
  μ '' {p | ¬Surjective (mfderiv IE IT μ p : E→L[ℝ]TD)}

theorem actual_moment_critical_values_complement_fiberwise (μ : M→TD) :
    (actualMomentCriticalValueSet (E:=E) μ)ᶜ =
      {a | ∀ p : M, μ p=a → Surjective (mfderiv IE IT μ p : E→L[ℝ]TD)} := by
  ext y
  change (¬∃ p : M, (¬Surjective (mfderiv IE IT μ p : E→L[ℝ]TD)) ∧ μ p=y) ↔ _
  constructor
  · intro h p hEq
    by_contra hn
    exact h ⟨p,hn,hEq⟩
  · intro h
    rintro ⟨p,hn,hEq⟩
    exact hn (h p hEq)

/-- This fixed native Lie-dual functional evaluates at the actual
period-one lattice generator, not at an arbitrary covector. -/
def actualMomentWallEvaluation (k : K→ℤ) : TD→L[ℝ]ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (actualWallLatticeGenerator k)

theorem actual_moment_wall_evaluation_surjective (k : K→ℤ) (hk : k≠0) :
    Surjective (actualMomentWallEvaluation k) := by
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one ℝ (actual_wall_lattice_generator_ne_zero k hk)
  let p := actualMomentAlgebraicDual.symm d
  have hp : p (actualWallLatticeGenerator k)=1 := by
    have hh : actualMomentAlgebraicDual p=d := actualMomentAlgebraicDual.apply_symm_apply d
    exact (congrArg (fun z : Module.Dual ℝ D=>z (actualWallLatticeGenerator k)) hh).trans hd
  intro a
  refine ⟨a • p,?_⟩
  change a*p (actualWallLatticeGenerator k)=a
  rw [hp,mul_one]

/-- Actual affine hyperplane: the equation is in the original
full Lie dual, and its direction is proper. -/
def actualAffineMomentValueWall (k : K→ℤ) (a : ℝ) : AffineSubspace ℝ TD :=
  (affineSpan ℝ ({a}:Set ℝ)).comap (actualMomentWallEvaluation k).toLinearMap.toAffineMap

theorem actual_affine_moment_value_wall_coe (k : K→ℤ) (a : ℝ) :
    (actualAffineMomentValueWall k a:Set TD)=actualMomentWallEvaluation k ⁻¹' {a} := by
  ext b
  exact AffineSubspace.mem_affineSpan_singleton ℝ ℝ

theorem actual_affine_moment_value_wall_ne_top (k : K→ℤ) (hk : k≠0) (a : ℝ) :
    actualAffineMomentValueWall k a≠⊤ := by
  obtain ⟨q,hq⟩ := actual_moment_wall_evaluation_surjective k hk (a+1)
  intro he
  have hm : q∈(actualAffineMomentValueWall k a:Set TD) := by simp [he]
  rw [actual_affine_moment_value_wall_coe] at hm
  have hh : actualMomentWallEvaluation k q=a := hm
  linarith

def actualMomentWallCensus (ψ : SmoothAction D G E M) (μ : M→TD) : Set TD :=
  ⋃ k : {k : K→ℤ // k≠0},actualMomentWallEvaluation k.val ⁻¹' actualWallLatticeHeights ψ μ k.val

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable (ψ : SmoothAction (CircleProductModel K) (K→Circle) E M)
  (w : SymplecticForm E M) (μ : M→(CircleProductModel K→L[ℝ]ℝ))

theorem actual_moment_critical_values_subset_wall_census (hμ : IsMomentMap ψ w μ) :
    actualMomentCriticalValueSet (E:=E) μ⊆actualMomentWallCensus ψ μ := by
  rintro y ⟨p,hp,rfl⟩
  obtain ⟨k,hk,hFixed⟩ :=
    (actual_stock_moment_rankloss_iff_whole_lattice_circle_fixed ψ w μ hμ p).mp hp
  have hF : p∈actualWallLatticeFixed ψ k := (actual_wall_lattice_fixed_iff_original ψ k p).mpr hFixed
  exact mem_iUnion.mpr ⟨⟨k,hk⟩,⟨⟨p,hF⟩,rfl⟩⟩

variable [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)]

omit [T2Space M] in
theorem actual_moment_wall_census_measurable_and_haar_null (hμ : IsMomentMap ψ w μ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    MeasurableSet (actualMomentWallCensus ψ μ) ∧ ν (actualMomentWallCensus ψ μ)=0 := by
  let S (k : {k : K→ℤ // k≠0}) := actualWallLatticeHeights ψ μ k.val
  have hS (k : {k : K→ℤ // k≠0}) : (S k).Countable :=
    actual_wall_lattice_heights_countable ψ w μ hμ k.val
  refine ⟨MeasurableSet.iUnion (fun k=>(hS k).measurableSet.preimage
    (actualMomentWallEvaluation k.val).continuous.measurable),?_⟩
  apply measure_iUnion_null_iff.mpr
  intro k
  change ν (actualMomentWallEvaluation k.val ⁻¹' S k)=0
  rw [←biUnion_preimage_singleton,measure_biUnion_null_iff (hS k)]
  intro a _ha
  rw [←actual_affine_moment_value_wall_coe]
  exact Measure.addHaar_affineSubspace ν _ (actual_affine_moment_value_wall_ne_top k.val k.property a)

theorem actual_original_moment_critical_values_haar_null (hμ : IsMomentMap ψ w μ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    ν (actualMomentCriticalValueSet (E:=E) μ)=0 :=
  nonpos_iff_eq_zero.mp ((measure_mono
    (actual_moment_critical_values_subset_wall_census ψ w μ hμ)).trans_eq
    (actual_moment_wall_census_measurable_and_haar_null ψ w μ hμ ν).2)

#print axioms actual_moment_critical_values_complement_fiberwise
#print axioms actual_moment_wall_evaluation_surjective
#print axioms actual_affine_moment_value_wall_ne_top
#print axioms actual_moment_critical_values_subset_wall_census
#print axioms actual_moment_wall_census_measurable_and_haar_null
#print axioms actual_original_moment_critical_values_haar_null
end CannasHarness.Smooth.Ch30CriticalTarget
