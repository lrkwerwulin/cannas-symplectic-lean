import CannasHarness.Chapter28ActualSurfaceModelLocalCover
import CannasHarness.Chapter28OrderedIntervalComparisonCover

/-! A CONSTRUCTED ordered finite cover by ACTUAL original-to-CP1-type
local symplectic comparisons, including original poles. Full original
source/target moment bands and closed consecutive-cell coverage are
proved. This is not yet the global compatibility/gluing induction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOrderedModelComparisonCover
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLiteralLevelReduction
open CannasHarness.Chapter29IntervalProjectionRegularity
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
open CannasHarness.Chapter28OriginalSaturatedHeightDomains
open CannasHarness.Chapter28ActualSurfaceModelLocalCover
open CannasHarness.Chapter28OrderedIntervalComparisonCover
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- Ordered FINITE data containing ACTUAL local comparison maps, not
just a cover by unnamed intervals or a statement that maps should exist. -/
structure ActualOrderedModelComparisonCover
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) where
  N : ℕ
  positive : 0 < N
  mesh : ℕ → ℝ
  strictMono_mesh : StrictMono mesh
  first : mesh 0 = a
  last : mesh N = b
  centers : Fin N → M
  comparisons : ∀ i : Fin N, ActualIntervalComparison (a := a) (b := b) ψ η μ (centers i)
  domain : Fin N → Set ℝ
  domain_open : ∀ i, IsOpen (domain i)
  source_band : ∀ i, (comparisons i).map.source = (fun x ↦ μ x generatorModel) ⁻¹' domain i
  target_band : ∀ i, (comparisons i).map.target = residualMoment a b ⁻¹' domain i
  closed_cell : ∀ i, Icc (mesh i.val) (mesh (i.val+1)) ⊆ domain i
  interval_cover : ∀ t ∈ Icc a b, ∃ i : Fin N, t ∈ Icc (mesh i.val) (mesh (i.val+1))
  original_cover : ∀ x : M, ∃ i : Fin N, x ∈ (comparisons i).map.source

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The target of an actual pole OR regular local comparison is the
FULL corresponding actual model moment band once its actual original
source is a full band. Uses the actual model single-orbit fibers. -/
theorem actual_local_comparison_target_full_band
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b)
    {p : M} (C : ActualIntervalComparison (a := a) (b := b) ψ η μ p)
    (J : Set ℝ) (hSrc : C.map.source = (fun x ↦ μ x generatorModel) ⁻¹' J) :
    C.map.target = residualMoment a b ⁻¹' J := by
  have hgen (z : OrbitQuotient a b) : residualDualMoment a b z generatorModel = residualMoment a b z :=
    residualDualMoment_generator a b z
  ext y
  constructor
  · intro hy
    have hx := C.map.map_target hy
    have hm := congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (C.moment _ hx)
    rw [C.map.right_inv hy,hgen] at hm
    have hxJ := hx
    rw [hSrc] at hxJ
    have hJ : μ (C.map.symm y) generatorModel ∈ J := hxJ
    change residualMoment a b y ∈ J
    exact hm ▸ hJ
  · intro hy
    have hI : residualMoment a b y ∈ Icc a b := by
      obtain ⟨z,rfl⟩ := originalProjection_surjective a b y
      exact levelMoment_mem_Icc a b z
    obtain ⟨x,hx⟩ : residualMoment a b y ∈ Set.range (fun x ↦ μ x generatorModel) := hRange.symm ▸ hI
    change μ x generatorModel = residualMoment a b y at hx
    have hxS : x ∈ C.map.source := by rw [hSrc];change μ x generatorModel ∈ J;rw [hx];exact hy
    have hMoment : residualMoment a b (C.map x) = residualMoment a b y := by
      have hm := congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel) (C.moment x hxS)
      rw [hgen,hx] at hm
      exact hm
    obtain ⟨u,hu⟩ := (moment_eq_iff_same_orbit (C.map x) y).mp hMoment
    exact hu ▸ C.target_saturated u _ (C.map.map_source hxS)

/-- CONSTRUCT ordered native original-to-model local comparisons over
the entire specified TRUE image interval. No finite cover, local maps,
ordering, source/target full-band property or bundle is an input. -/
theorem exists_actual_ordered_model_comparison_cover_of_image
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (hBound : ∀ x : M, a ≤ μ x generatorModel ∧ μ x generatorModel ≤ b)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b) :
    Nonempty (ActualOrderedModelComparisonCover (a := a) (b := b) ψ η μ) := by
  let C : ∀ p : M, ActualIntervalComparison (a := a) (b := b) ψ η μ p :=
    fun p ↦ Classical.choice (exists_actual_interval_comparison_at_every_point ψ η μ hm hη hEff hBound hRange p)
  have hBands (p : M) : ∃ J : Set ℝ, IsOpen J ∧
      (C p).map.source = (fun x ↦ μ x generatorModel) ⁻¹' J :=
    original_saturated_open_eq_height_band ψ η μ hm hη hEff
      (C p).map.source (C p).map.open_source (C p).source_saturated
  choose J hJ hSource using hBands
  have hCenter (p : M) : μ p generatorModel ∈ J p := by
    have hp := (C p).center
    rw [hSource p] at hp
    exact hp
  have hCover : Icc a b ⊆ ⋃ p : M, J p := by
    intro t ht
    obtain ⟨p,hp⟩ : t ∈ Set.range (fun x ↦ μ x generatorModel) := hRange.symm ▸ ht
    exact mem_iUnion.mpr ⟨p,hp ▸ hCenter p⟩
  obtain ⟨N,hN,c,index,hMono,h0,hLast,hCell,hInterval⟩ := exists_ordered_interval_cover J hJ a b hab hCover
  refine ⟨⟨N,hN,c,hMono,h0,hLast,index,fun i ↦ C (index i),fun i ↦ J (index i),
    fun i ↦ hJ (index i),fun i ↦ hSource (index i),?_,hCell,hInterval,?_⟩⟩
  · intro i
    exact actual_local_comparison_target_full_band ψ η μ hRange (C (index i)) (J (index i)) (hSource (index i))
  · intro x
    obtain ⟨i,hi⟩ := hInterval (μ x generatorModel) (hBound x)
    refine ⟨i,?_⟩
    rw [hSource (index i)]
    exact hCell i hi

end CannasHarness.Chapter28ActualOrderedModelComparisonCover
