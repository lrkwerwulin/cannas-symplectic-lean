import CannasHarness.Chapter28CompactOriginalCircleMoment
import CannasHarness.Chapter28RegularToricFree
import CannasHarness.Chapter29IntervalResidualFullMomentMap

/-! Actual ORIGINAL compact effective Hamiltonian Circle surface:
all nonfixed points are regular and FREE. No regularity, finite stabilizer,
or semifree-action assumption is supplied. This is not fiber connectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalCircleSemifree
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28RegularToricFree
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]

/-- The actual scalar generator spans the unchanged native Circle tangent
line. Nonfixed points therefore have injective ACTUAL orbit derivative. -/
theorem originalCircle_orbitDerivative_injective_of_nonfixed
    (ψ : SmoothAction CircleModel Circle ℂ M) (p : M)
    (hp : ¬ ∀ u : Circle, ψ.action u p = p) : Function.Injective (orbitLinear ψ p) := by
  have hv : ψ.fundamental unitPeriodGenerator p ≠ 0 := by
    intro hz
    exact hp ((actualCircle_fixed_iff_fundamental_zero ψ p).mpr hz)
  apply (injective_iff_map_eq_zero (orbitLinear ψ p).toAddMonoidHom).mpr
  intro X hX
  have hspan := unitLieCoordinate_smul_generator X
  have he : unitLieCoordinate X • ψ.fundamental unitPeriodGenerator p = 0 := by
    change unitLieCoordinate X • orbitLinear ψ p generatorModel = 0
    rw [← map_smul,hspan]
    exact hX
  have hc : unitLieCoordinate X = 0 := (smul_eq_zero.mp he).resolve_right hv
  rw [hc,zero_smul] at hspan
  exact hspan.symm

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] in
/-- Original compact Hamiltonian Circle surfaces automatically meet the
precise toric half-dimension definition in their original native models. -/
theorem originalCircle_toric
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) : IsSymplecticToric ψ η μ := by
  refine ⟨hη,hm,hEff,?_⟩
  simp [CircleModel,Complex.finrank_real_complex]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Actual original moment is regular at every nonfixed original point. -/
theorem originalCircle_regular_of_nonfixed
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (p : M) (hp : ¬ ∀ u : Circle, ψ.action u p = p) :
    Function.Surjective (momentLinear (E := ℂ) μ p) :=
  (moment_surjective_iff_orbit_injective ψ η μ hm p).mpr
    (originalCircle_orbitDerivative_injective_of_nonfixed ψ p hp)

/-- Original compact connected effective Hamiltonian Circle SURFACE
has no nontrivial finite exceptional stabilizers, anywhere on M.
The general regular-toric proof is REUSED after deriving regularity. -/
theorem originalCircle_nonfixed_point_free
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (p : M) (hp : ¬ ∀ u : Circle, ψ.action u p = p) :
    ∀ u : Circle, ψ.action u p = p → u = 1 :=
  regular_toric_point_free ψ η μ (originalCircle_toric ψ η μ hm hη hEff) p
    (originalCircle_regular_of_nonfixed ψ η μ hm p hp)

/-- Literal stabilizer subgroup dichotomy: only the actual full circle
at fixed points and the actual trivial subgroup elsewhere can occur. -/
theorem originalCircle_stabilizer_dichotomy
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M) :
    ψ.stabilizer p = ⊥ ∨ ψ.stabilizer p = ⊤ := by
  by_cases hp : ∀ u : Circle, ψ.action u p = p
  · right
    exact top_unique (fun u _ ↦ hp u)
  · left
    apply le_antisymm
    · intro u hu
      exact originalCircle_nonfixed_point_free ψ η μ hm hη hEff p hp u hu
    · exact bot_le

end CannasHarness.Chapter28OriginalCircleSemifree
