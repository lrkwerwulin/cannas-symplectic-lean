import CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits
import CannasHarness.Chapter28SingletonLevelExtrema

/-! Exactly TWO fixed points on the ACTUAL original compact connected
effective Hamiltonian standard-Circle surface. The native moment, native
symplectic form and actual action are unchanged. Global single-orbit
fibers and constructed local pole normal forms force fixed points to
be the actual global extrema. No fixed-point count is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28CompactOriginalCircleMoment
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits
open CannasHarness.Chapter28SingletonLevelExtrema
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- At an actual fixed point the ENTIRE original scalar moment level is
its singleton. This follows from global single-orbit fibers, not from
only the local isolated fixed-point normal form. -/
theorem original_fixed_scalar_level_singleton
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M)
    (hp : ∀ u : Circle, ψ.action u p = p) :
    ∀ q : M, μ q generatorModel = μ p generatorModel → q = p := by
  intro q he
  obtain ⟨u,hu⟩ := (original_moment_eq_iff_same_orbit ψ η μ hm hη hEff p q).mp he.symm
  exact hu.symm.trans (hp u)

/-- Every actual original fixed point is a GLOBAL moment maximum or
minimum. In particular, no extra interior fixed levels exist. -/
theorem original_fixed_is_global_extremum
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M)
    (hp : ∀ u : Circle, ψ.action u p = p) :
    (∀ q : M, μ q generatorModel ≤ μ p generatorModel) ∨
      (∀ q : M, μ p generatorModel ≤ μ q generatorModel) := by
  let H := fun q ↦ μ q generatorModel
  have hH : ContMDiff MI RI 1 H := (scalar_moment_contMDiff ψ η μ hm).of_le (by simp)
  have hHam (q : M) (v : ℂ) :
      mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v] :=
    hm.hamiltonian unitPeriodGenerator q v
  have hCrit := (original_moment_critical_iff_fixed ψ η H hHam p).mpr hp
  obtain ⟨W,hW,hpW,hExtr⟩ :=
    original_critical_strict_extremum ψ η hEff hη H hH hHam p hCrit
  have hs : ∀ q : M, H q = H p → q = p :=
    original_fixed_scalar_level_singleton ψ η μ hm hη hEff p hp
  rcases hExtr with hMax|hMin
  · apply Or.inl
    apply global_max_of_local_max_singleton_level H hH.continuous p _ hs
    filter_upwards [hW.mem_nhds hpW] with q hq
    by_cases he : q = p
    · exact le_of_eq (congrArg H he)
    · exact le_of_lt (hMax q hq he)
  · apply Or.inr
    apply global_min_of_local_min_singleton_level H hH.continuous p _ hs
    filter_upwards [hW.mem_nhds hpW] with q hq
    by_cases he : q = p
    · exact le_of_eq (congrArg H he).symm
    · exact le_of_lt (hMin q hq he)

/-- Complete ORIGINAL two-pole theorem with the literal positive attained
moment interval, actual endpoint values and EXACT fixed-locus equality.
The interval and both original points are constructed from raw inputs. -/
theorem original_exactly_two_fixed_points
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) :
    ∃ (a b : ℝ) (pMin pMax : M), a < b ∧ pMin ≠ pMax ∧
      μ pMin generatorModel = a ∧ μ pMax generatorModel = b ∧
      (∀ q : M, a ≤ μ q generatorModel ∧ μ q generatorModel ≤ b) ∧
      Set.range (fun q ↦ μ q generatorModel) = Icc a b ∧
      (∀ u : Circle, ψ.action u pMin = pMin) ∧ (∀ u : Circle, ψ.action u pMax = pMax) ∧
      {q : M | ∀ u : Circle, ψ.action u q = q} = {pMin,pMax} := by
  let H := fun q ↦ μ q generatorModel
  have hH : ContMDiff MI RI 1 H := (scalar_moment_contMDiff ψ η μ hm).of_le (by simp)
  have hHam (q : M) (v : ℂ) :
      mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v] :=
    hm.hamiltonian unitPeriodGenerator q v
  obtain ⟨a,b,pMin,pMax,hab,hne,hMin,hMax,hBound,hRange,hpMin,hpMax⟩ :=
    original_positive_interval_and_extremal_fixed_points ψ η hEff H hH hHam
  refine ⟨a,b,pMin,pMax,hab,hne,hMin,hMax,hBound,hRange,hpMin,hpMax,?_⟩
  ext q
  constructor
  · intro hq
    rcases original_fixed_is_global_extremum ψ η μ hm hη hEff q hq with hqMax|hqMin
    · have he : H q = H pMax := le_antisymm ((hBound q).2.trans_eq hMax.symm) (hqMax pMax)
      have hqp := original_fixed_scalar_level_singleton ψ η μ hm hη hEff pMax hpMax q he
      exact Or.inr (mem_singleton_iff.mpr hqp)
    · have he : H q = H pMin := le_antisymm (hqMin pMin) (hMin.trans_le (hBound q).1)
      have hqp := original_fixed_scalar_level_singleton ψ η μ hm hη hEff pMin hpMin q he
      exact Or.inl hqp
  · intro hq
    rcases hq with hq|hq
    · subst q; exact hpMin
    · have hqp := mem_singleton_iff.mp hq
      subst q; exact hpMax

/-- Critical points of the literal original scalar moment are EXACTLY
those two original endpoint fixed points. -/
theorem original_exactly_two_critical_points
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) :
    ∃ (a b : ℝ) (pMin pMax : M), a < b ∧ pMin ≠ pMax ∧
      μ pMin generatorModel = a ∧ μ pMax generatorModel = b ∧
      {q : M | (mfderiv MI RI (fun q ↦ μ q generatorModel) q : ℂ →L[ℝ] ℝ) = 0} = {pMin,pMax} := by
  obtain ⟨a,b,pMin,pMax,hab,hne,hMin,hMax,_hBound,_hRange,_hpMin,_hpMax,hFixed⟩ :=
    original_exactly_two_fixed_points ψ η μ hm hη hEff
  refine ⟨a,b,pMin,pMax,hab,hne,hMin,hMax,?_⟩
  rw [← hFixed]
  ext q
  exact original_moment_critical_iff_fixed ψ η (fun q ↦ μ q generatorModel)
    (fun r v ↦ hm.hamiltonian unitPeriodGenerator r v) q

end CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
