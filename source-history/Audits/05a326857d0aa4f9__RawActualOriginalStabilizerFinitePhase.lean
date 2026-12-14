import CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Topology ContDiff Manifold
namespace RawActualOriginalStabilizerFinitePhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

theorem raw_original_full_H_component_finite_phases
    (ψ : SmoothAction D G E M) (p : M) :
    ∃ (k : ℕ) (a : Fin k → N → ℤ) (f : (Fin k → Circle) →* ψ.stabilizer p),
      k = finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) ∧
      (∀ t : Fin k → Circle,(f t).val = actualIntegerArrayMonomial a t) ∧
      Continuous f ∧ range f = connectedComponent (1 : ψ.stabilizer p) ∧
      ∀ g : ψ.stabilizer p, (f ⁻¹' {g}).Finite := by
  obtain ⟨k,a,f,hDim,-,hmark,hf,hC,hFin⟩ := exists_actualOriginalStabilizer_finite_phase ψ p
  exact ⟨k,a,f,hDim,hmark,hf,hC,hFin⟩

/-- Linear independence over the reals is not a saturated ambient
lattice mark: the same real generator doubled has a nontrivial phase
kernel on the actual period-one circle. -/
theorem raw_double_integer_slot_finite_kernel_not_injective :
    let a : Fin 1 → Fin 1 → ℤ := fun _ _ ↦ 2
    LinearIndependent ℝ (fun j ↦ realIntegerLatticePoint (a j)) ∧
      (actualIntegerArrayMonomial a).ker.carrier.Finite ∧
      ¬Injective (actualIntegerArrayMonomial a) := by
  let a : Fin 1 → Fin 1 → ℤ := fun _ _ ↦ 2
  change LinearIndependent ℝ (fun j ↦ realIntegerLatticePoint (a j)) ∧
    (actualIntegerArrayMonomial a).ker.carrier.Finite ∧ ¬Injective (actualIntegerArrayMonomial a)
  have hInd : LinearIndependent ℝ (fun j ↦ realIntegerLatticePoint (a j)) := by
    apply linearIndependent_unique_iff.mpr
    intro h
    have hx := congrFun h (0 : Fin 1)
    change (2:ℝ)=0 at hx
    norm_num at hx
  refine ⟨hInd,actualIntegerArrayMonomial_finite_kernel a hInd,?_⟩
  let t : Fin 1 → Circle := fun _ ↦ Circle.exp Real.pi
  have hn : t ≠ 1 := fun h ↦ Circle.exp_pi_ne_one (congrFun h (0:Fin 1))
  have hon : actualIntegerArrayMonomial a t = 1 := by
    funext n
    change (∏ j : Fin 1, (Circle.exp Real.pi) ^ (2:ℤ))=1
    rw [Fin.prod_univ_one,← Circle.exp_intCast_mul]
    simpa only [Int.cast_ofNat] using Circle.exp_two_pi
  exact fun h ↦ hn (h (hon.trans (map_one (actualIntegerArrayMonomial a)).symm))

#print axioms raw_original_full_H_component_finite_phases
#print axioms raw_double_integer_slot_finite_kernel_not_injective
end RawActualOriginalStabilizerFinitePhase
