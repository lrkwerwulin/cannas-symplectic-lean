import CannasHarness.Chapter28OriginalCircleRegularComparison
import CannasHarness.Chapter28ActualIntervalModelTopology
import CannasHarness.Chapter28OriginalSaturatedHeightDomains

/-! Construct native original-surface-to-ACTUAL-interval-reduction local
comparisons at EVERY original point, poles included. The source action,
original atlas, full moment and native two-form are unchanged. The actual
model topology hypotheses, regular charts and pole charts are proved,
not supplied as missing comparison premises. Global gluing is separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSurfaceModelLocalCover
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualSymplectic
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter28OriginalRegularHeightSection
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28CompactOriginalCircleMoment
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
open CannasHarness.Chapter28EffectiveSurfacePoleUniqueness
open CannasHarness.Chapter28OriginalCircleRegularComparison
open CannasHarness.Chapter28ActualIntervalModelTopology
open CannasHarness.Chapter28OriginalSaturatedHeightDomains
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- An actual ORIGINAL-to-MODEL local symplectic comparison. This is a
container for the CONSTRUCTED maps below, not an added existence axiom. -/
structure ActualIntervalComparison
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (p : M) where
  map : OpenPartialHomeomorph M (OrbitQuotient a b)
  center : p ∈ map.source
  smooth : ContMDiffOn MI MI ∞ map map.source
  inverse_smooth : ContMDiffOn MI MI ∞ map.symm map.target
  source_saturated : ∀ (u : Circle) (x : M), x ∈ map.source → ψ.action u x ∈ map.source
  target_saturated : ∀ (u : Circle) (y : OrbitQuotient a b), y ∈ map.target → residualAction u y ∈ map.target
  equivariant : ∀ (u : Circle) (x : M), x ∈ map.source → map (ψ.action u x) = residualAction u (map x)
  moment : ∀ x ∈ map.source, residualDualMoment a b (map x) = μ x
  form : ∀ x ∈ map.source, Form.pullback map (actualQuotientSymplecticForm hab).form x = η.form x

/-- EVERY original point admits a CONSTRUCTED actual local comparison
with the ACTUAL bounded-interval two-coordinate reduction, not merely
a local Darboux plane. True original image bounds/range are retained;
the following theorem derives the whole image interval too. -/
theorem exists_actual_interval_comparison_at_every_point
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (hBound : ∀ x : M, a ≤ μ x generatorModel ∧ μ x generatorModel ≤ b)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b) (p : M) :
    Nonempty (ActualIntervalComparison (a := a) (b := b) ψ η μ p) := by
  let H : M → ℝ := fun x ↦ μ x generatorModel
  have hH : ContMDiff MI RI 1 H := (scalar_moment_contMDiff ψ η μ hm).of_le (by simp)
  have hHam (x : M) (v : ℂ) : mfderiv MI RI H x v = η.form x ![ψ.fundamental unitPeriodGenerator x,v] :=
    hm.hamiltonian unitPeriodGenerator x v
  by_cases hp : ∀ u : Circle, ψ.action u p = p
  · have hEnd : H p = a ∨ H p = b := by
      rcases original_fixed_is_global_extremum ψ η μ hm hη hEff p hp with hMax|hMin
      · obtain ⟨q,hq⟩ : b ∈ Set.range H := hRange.symm ▸ (show b ∈ Icc a b from ⟨(hab).le,le_rfl⟩)
        have hle : b ≤ H p := hq ▸ hMax q
        exact Or.inr (le_antisymm (hBound p).2 hle)
      · obtain ⟨q,hq⟩ : a ∈ Set.range H := hRange.symm ▸ (show a ∈ Icc a b from ⟨le_rfl,(hab).le⟩)
        have hle : H p ≤ a := hq ▸ hMin q
        exact Or.inl (le_antisymm hle (hBound p).1)
    obtain ⟨_i,_hi,e,hpE,_ht,_hePole,heF,heI,heSat,heTarget,heEq,heMom,heForm⟩ :=
      exists_actual_surface_interval_pole_comparison ψ η hEff p hp hη H hH hHam hBound hEnd
    refine ⟨⟨e,hpE,heF,heI,fun u x hx ↦ (heSat u x).mpr hx,heTarget,heEq,?_,heForm⟩⟩
    intro x hx
    calc
      residualDualMoment a b (e x) = scalarCovectorMap (residualMoment a b (e x)) := rfl
      _ = scalarCovectorMap (μ x generatorModel) := by rw [heMom x hx]
      _ = μ x := scalarCovectorMap_readout (μ x)
  · have hLower : H p ≠ a := by
      intro he
      apply hp
      apply original_local_extremum_fixed ψ η H hH hHam p (Or.inl ?_)
      exact Filter.Eventually.of_forall (fun x ↦ he ▸ (hBound x).1)
    have hUpper : H p ≠ b := by
      intro he
      apply hp
      apply original_local_extremum_fixed ψ η H hH hHam p (Or.inr ?_)
      exact Filter.Eventually.of_forall (fun x ↦ he ▸ (hBound x).2)
    have hpI : H p ∈ Ioo a b :=
      ⟨lt_of_le_of_ne (hBound p).1 hLower.symm,lt_of_le_of_ne (hBound p).2 hUpper⟩
    obtain ⟨q,hq,_hOrbit⟩ := each_interval_fiber_single_orbit hab (H p) ⟨hpI.1.le,hpI.2.le⟩
    have hqI : residualMoment a b q ∈ Ioo a b := hq.symm ▸ hpI
    have hqNon : ¬∀ u : Circle, residualAction u q = q := by
      intro hFix
      have hneg := (interior_stabilizer_iff q hqI (-1)).mp (hFix (-1))
      have he := congrArg (fun u : Circle ↦ (u : ℂ)) hneg
      norm_num at he
    letI : CompactSpace (OrbitQuotient a b) := actualIntervalModel_compact hab
    letI : T2Space (OrbitQuotient a b) := actualIntervalModel_t2 hab
    letI : ConnectedSpace (OrbitQuotient a b) := actualIntervalModel_connected hab
    let χ := residualSmoothAction (a := a) (b := b)
    let θ := actualQuotientSymplecticForm hab
    let ν := residualDualMoment a b
    have hn : IsMomentMap χ θ ν := residualDualMoment_isMomentMap
    have hθ : χ.IsSymplectic θ := residualAction_isSymplectic
    have hEffN : χ.IsEffective := by
      intro u hu
      apply residualAction_faithful hab
      funext y
      exact (hu y).trans (residualAction_one y).symm
    have hFull : μ p = ν q := by
      rw [← scalarCovectorMap_readout (μ p)]
      change scalarCovectorMap (H p) = scalarCovectorMap (residualMoment a b q)
      rw [hq]
    obtain ⟨_J,_hJ,_hpJ,e,_hsrc,_htgt,hep,_heCenter,heF,heI,heSrc,heTgt,heEq,heMom,heForm⟩ :=
      exists_actual_circle_regular_full_band_comparison ψ χ η θ μ ν hm hn hη hθ hEff hEffN p q hp hqNon hFull
    exact ⟨⟨e,hep,heF,heI,heSrc,heTgt,heEq,heMom,heForm⟩⟩

end CannasHarness.Chapter28ActualSurfaceModelLocalCover
