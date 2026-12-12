import CannasHarness.Chapter28OriginalRegularHeightSection
import CannasHarness.Chapter28OriginalSingularHeightSection

/-! Global single-orbit fibers for the ACTUAL original compact connected
effective Hamiltonian standard-Circle surface. All quotient height charts
are constructed using actual regular products or actual primitive pole
charts. Global injectivity is proved by the fresh checked abstract height
theorem, not supplied as a connected-fiber or covering-space premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleOrbitQuotient
open CannasHarness.Chapter28OriginalRegularHeightSection
open CannasHarness.Chapter28OriginalSingularHeightSection
open CannasHarness.Chapter28CompactHeightInjectivity
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]

/-- Literal original scalar moment invariance, as a proof term usable
by the inherited actual orbit-quotient height definition. -/
def originalMomentInvariant
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ) :
    ∀ (u : Circle) (q : M), μ (ψ.action u q) generatorModel = μ q generatorModel :=
  fun u q ↦ congrArg (fun ξ : CircleModel →L[ℝ] ℝ ↦ ξ generatorModel)
    (originalCircle_moment_invariant ψ η μ hm u q)

/-- The descended ORIGINAL moment on the actual original orbit quotient.
No new topology or moment-kernel quotient is installed. -/
def originalMomentOrbitHeight
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ) : ActualCircleOrbitSpace ψ → ℝ :=
  actualOrbitHeight ψ (fun q ↦ μ q generatorModel) (originalMomentInvariant ψ η μ hm)

@[simp] theorem originalMomentOrbitHeight_projection
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ) (p : M) :
    originalMomentOrbitHeight ψ η μ hm (actualCircleOrbitProjection ψ p) = μ p generatorModel := rfl

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- RAW ORIGINAL existence of all local inverse-height sections. There
is no supplied regularity, free action, fixed isolation or chart. -/
theorem exists_original_heightSection_at_every_point
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M) :
    Nonempty (OriginalHeightSectionAt ψ (fun q ↦ μ q generatorModel) p) := by
  by_cases hp : ∀ u : Circle, ψ.action u p = p
  · have hH : ContMDiff MI RI 1 (fun q ↦ μ q generatorModel) :=
      (scalar_moment_contMDiff ψ η μ hm).of_le (by simp)
    have hHam (q : M) (v : ℂ) :
        mfderiv MI RI (fun q ↦ μ q generatorModel) q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v] :=
      hm.hamiltonian unitPeriodGenerator q v
    exact exists_original_singular_heightSection ψ η hEff hη (fun q ↦ μ q generatorModel) hH hHam p hp
  · exact exists_original_regular_heightSection ψ η μ hm hη hEff p hp

/-- The actual original orbit quotient has globally INJECTIVE original
moment height. No connectedness of original moment fibers is assumed. -/
theorem originalMomentOrbitHeight_injective
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) :
    Function.Injective (originalMomentOrbitHeight ψ η μ hm) := by
  apply compact_height_injective (originalMomentOrbitHeight ψ η μ hm)
    (continuous_actualOrbitHeight ψ (fun q ↦ μ q generatorModel)
      (originalMomentInvariant ψ η μ hm) (scalar_moment_contMDiff ψ η μ hm).continuous)
  intro a
  obtain ⟨p,rfl⟩ := actualCircleOrbitProjection_surjective ψ a
  obtain ⟨C⟩ := exists_original_heightSection_at_every_point ψ η μ hm hη hEff p
  exact originalHeightSection_orbitHeightChart ψ (fun q ↦ μ q generatorModel)
    (originalMomentInvariant ψ η μ hm) p C

/-- Exact whole ORIGINAL scalar moment equality iff the two original
points lie on a SINGLE actual full standard-Circle orbit. -/
theorem original_moment_eq_iff_same_orbit
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p q : M) :
    μ p generatorModel = μ q generatorModel ↔ ∃ u : Circle, ψ.action u p = q := by
  constructor
  · intro he
    apply (actualCircleOrbitProjection_eq_iff ψ p q).mp
    exact originalMomentOrbitHeight_injective ψ η μ hm hη hEff he
  · rintro ⟨u,rfl⟩
    exact (originalMomentInvariant ψ η μ hm u p).symm

/-- GLOBAL ORIGINAL SINGLE-ORBIT FIBERS, derived from raw native original
hypotheses, not from a connected-fiber assumption. -/
theorem original_scalar_moment_fiber_single_orbit
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M) :
    (fun q ↦ μ q generatorModel) ⁻¹' {μ p generatorModel} = ψ.orbit p := by
  ext q
  change μ q generatorModel = μ p generatorModel ↔ ∃ u : Circle, ψ.action u p = q
  rw [eq_comm]
  exact original_moment_eq_iff_same_orbit ψ η μ hm hη hEff p q

/-- The literal full native covector-valued moment has the same whole
single-orbit fibers, without changing its Lie coordinate. -/
theorem original_full_moment_fiber_single_orbit
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M) :
    μ ⁻¹' {μ p} = ψ.orbit p := by
  rw [← original_scalar_moment_fiber_single_orbit ψ η μ hm hη hEff p]
  ext q
  exact (scalar_moment_eq_iff μ q p).symm

/-- Original full fibers are connected, as a CONSEQUENCE of the actual
single-orbit theorem and actual connected standard Circle. -/
theorem original_full_moment_fiber_connected
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M) :
    IsConnected (μ ⁻¹' {μ p}) := by
  rw [original_full_moment_fiber_single_orbit ψ η μ hm hη hEff p]
  exact isConnected_range ((ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous)

end CannasHarness.Chapter28OriginalCircleGlobalSingleOrbits
