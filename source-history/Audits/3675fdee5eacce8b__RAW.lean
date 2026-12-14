import CannasHarness.Chapter18ActualOneProperIntegral
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Read the original compactness premise directly on the given smooth
integrals and exercise the non-surjective, multi-integral case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology

namespace RawOneProperIntegral

open CannasHarness.Ch18OriginalOneProperIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

theorem raw_literal_one_proper_fiber_compact
    (f : Fin n → M → ℝ) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f i))
    (k : Fin n) (hk : IsProperMap (f k)) (c : Fin n → ℝ) (p : M)
    (hp : (fun i => f i p) = c) :
    IsCompact {x | (fun i => f i x) = c} ∧
    IsCompact (connectedComponentIn {x | (fun i => f i x) = c} p) := by
  let F : Set M := {x | (fun i => f i x) = c}
  let q : F := ⟨p,hp⟩
  have hfc (i : Fin n) := (hf i).continuous
  exact ⟨actual_integralFiber_compact_of_one f hfc k hk c,
    (actual_integralFiber_component_compact_of_one f hfc k hk c q).2⟩

abbrev Plane := ℝ × ℝ
abbrev Phase := Plane × Plane

private def planeEnergy (u : Plane) : ℝ := u.1^2+u.2^2
private def totalEnergy (u : Phase) : ℝ := planeEnergy u.1 + planeEnergy u.2
private def oscillatorIntegrals (i : Fin 2) (u : Phase) : ℝ :=
  ![totalEnergy u, planeEnergy u.2] i

private theorem totalEnergy_continuous : Continuous totalEnergy := by
  unfold totalEnergy planeEnergy
  fun_prop

/-- True coercivity: every ultrafilter with convergent total energy
is eventually in one compact phase-space ball. -/
private theorem totalEnergy_proper : IsProperMap totalEnergy := by
  rw [isProperMap_iff_ultrafilter_of_t2]
  refine ⟨totalEnergy_continuous,?_⟩
  intro U b hb
  let C : ℝ := |b|+1
  have hc : b < C := by dsimp [C]; linarith [le_abs_self b]
  have hc' : 0 ≤ C := by dsimp [C]; positivity
  have hb' : ∀ᶠ u in (U : Filter Phase), totalEnergy u < C :=
    hb.eventually (gt_mem_nhds hc)
  have hBall : Metric.closedBall (0 : Phase) (C+1) ∈ U := by
    change ∀ᶠ u in (U : Filter Phase), u ∈ Metric.closedBall (0 : Phase) (C+1)
    filter_upwards [hb'] with u hu
    unfold totalEnergy planeEnergy at hu
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff, abs_le]
    constructor <;> constructor <;> constructor <;> nlinarith [
      sq_nonneg u.1.1, sq_nonneg u.1.2, sq_nonneg u.2.1, sq_nonneg u.2.2,
      sq_nonneg (u.1.1-1), sq_nonneg (u.1.1+1), sq_nonneg (u.1.2-1), sq_nonneg (u.1.2+1),
      sq_nonneg (u.2.1-1), sq_nonneg (u.2.1+1), sq_nonneg (u.2.2-1), sq_nonneg (u.2.2+1)]
  obtain ⟨u,_,hu⟩ := (isCompact_closedBall (0 : Phase) (C+1)).ultrafilter_le_nhds' U hBall
  exact ⟨u,hu⟩

private theorem oscillatorIntegrals_continuous (i : Fin 2) : Continuous (oscillatorIntegrals i) := by
  fin_cases i
  · exact totalEnergy_continuous
  · change Continuous (fun u : Phase => planeEnergy u.2)
    unfold planeEnergy
    fun_prop

/-- On the actual pair of two oscillator energies, a realized joint
value has a compact nonempty component but a negative total energy
value has an empty level, despite joint properness. -/
theorem raw_two_oscillators_realized_and_empty :
    IsProperMap (jointIntegralReadout oscillatorIntegrals) ∧
    (∃ p : Phase,
      (connectedComponentIn (actualIntegralFiber oscillatorIntegrals ![2,1]) p).Nonempty ∧
      IsCompact (connectedComponentIn (actualIntegralFiber oscillatorIntegrals ![2,1]) p)) ∧
    actualIntegralFiber oscillatorIntegrals ![-1,0] = ∅ := by
  have h0 : IsProperMap (oscillatorIntegrals 0) := totalEnergy_proper
  refine ⟨actual_jointIntegral_proper_of_one oscillatorIntegrals oscillatorIntegrals_continuous 0 h0,
    ?_,?_⟩
  · let p : Phase := ((1,0),(1,0))
    have hp : jointIntegralReadout oscillatorIntegrals p = ![2,1] := by
      funext i
      fin_cases i <;> norm_num [jointIntegralReadout,oscillatorIntegrals,totalEnergy,planeEnergy,p]
    exact (actual_integralFiber_compact_component_exists_iff oscillatorIntegrals
      oscillatorIntegrals_continuous 0 h0 ![2,1]).mpr ⟨p,hp⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have heq : jointIntegralReadout oscillatorIntegrals p = ![-1,0] := hp
    have hu := congrFun heq (0 : Fin 2)
    change totalEnergy p = -1 at hu
    have hnn : 0 ≤ totalEnergy p := by unfold totalEnergy planeEnergy; positivity
    linarith

#print axioms raw_literal_one_proper_fiber_compact
#print axioms raw_two_oscillators_realized_and_empty

end RawOneProperIntegral
