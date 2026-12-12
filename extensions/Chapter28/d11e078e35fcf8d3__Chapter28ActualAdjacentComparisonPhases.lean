import CannasHarness.Chapter28OriginalOrderedModelComparisonCover
import CannasHarness.Chapter28ActualComparisonTransitionPhase

/-! Apply actual phase extraction to the CONSTRUCTED ordered finite
original-to-model comparison cover. Every adjacent internal mesh height
is genuinely regular; its common full original moment-band phase is
constructed smoothly in the ACTUAL native Circle. No adjacent phase,
local lift or overlap compatibility is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAdjacentComparisonPhases
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualSymplectic
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
open CannasHarness.Chapter28ActualIntervalModelTopology
open CannasHarness.Chapter28ActualOrderedModelComparisonCover
open CannasHarness.Chapter28ActualComparisonTransitionPhase
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Actual original points over the interior of the TRUE image interval
are nonfixed; global original fixed extrema and actual attained image
values rule out a silently assumed regularity condition. -/
theorem original_interior_point_nonfixed
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (a b : ℝ) (hab : a < b)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b)
    (p : M) (hp : μ p generatorModel ∈ Ioo a b) : ¬∀ u : Circle, ψ.action u p = p := by
  intro hFixed
  rcases original_fixed_is_global_extremum ψ η μ hm hη hEff p hFixed with hMax|hMin
  · obtain ⟨q,hq⟩ : b ∈ Set.range (fun x ↦ μ x generatorModel) :=
      hRange.symm ▸ (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
    have hh := hMax q
    change μ q generatorModel = b at hq
    rw [hq] at hh
    exact (not_le_of_gt hp.2) hh
  · obtain ⟨q,hq⟩ : a ∈ Set.range (fun x ↦ μ x generatorModel) :=
      hRange.symm ▸ (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
    have hh := hMin q
    change μ q generatorModel = a at hq
    rw [hq] at hh
    exact (not_le_of_gt hp.1) hh

variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- ALL adjacent internal cuts in a genuine constructed ordered cover
have a CONSTRUCTED actual smooth transition phase, uniformly on a full
original moment neighborhood. This is not an assumed Čech cocycle or a
pointwise-only phase identification. -/
theorem ordered_cover_actual_adjacent_phases
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective)
    (hRange : Set.range (fun x ↦ μ x generatorModel) = Icc a b)
    (C : ActualOrderedModelComparisonCover (a := a) (b := b) ψ η μ) :
    ∀ i : Fin (C.N-1),
      let left : Fin C.N := ⟨i.val,by omega⟩
      let right : Fin C.N := ⟨i.val+1,by omega⟩
      ∃ J : Set ℝ, IsOpen J ∧ C.mesh (i.val+1) ∈ J ∧
        (fun x ↦ μ x generatorModel) ⁻¹' J ⊆
          (C.comparisons left).map.source ∩ (C.comparisons right).map.source ∧
        ∃ h : ℝ → Circle, ContMDiffOn RI CI ∞ h J ∧
          ∀ x : M, μ x generatorModel ∈ J →
            (C.comparisons right).map x = residualAction (h (μ x generatorModel)) ((C.comparisons left).map x) := by
  intro i
  let left : Fin C.N := ⟨i.val,by omega⟩
  let right : Fin C.N := ⟨i.val+1,by omega⟩
  have hI : C.mesh (i.val+1) ∈ Ioo a b := by
    have hLow := C.strictMono_mesh (show (0 : ℕ) < i.val+1 by omega)
    have hHigh := C.strictMono_mesh (show i.val+1 < C.N by omega)
    exact ⟨C.first.symm.trans_lt hLow,hHigh.trans_eq C.last⟩
  obtain ⟨p,hp⟩ : C.mesh (i.val+1) ∈ Set.range (fun x ↦ μ x generatorModel) :=
    hRange.symm ▸ ⟨hI.1.le,hI.2.le⟩
  change μ p generatorModel = C.mesh (i.val+1) at hp
  have hpNon := original_interior_point_nonfixed ψ η μ hm hη hEff a b hab hRange p (hp.symm ▸ hI)
  have hpLeft : p ∈ (C.comparisons left).map.source := by
    rw [C.source_band left]
    change μ p generatorModel ∈ C.domain left
    rw [hp]
    apply C.closed_cell left
    change C.mesh (i.val+1) ∈ Icc (C.mesh i.val) (C.mesh (i.val+1))
    exact ⟨C.strictMono_mesh.monotone (Nat.le_succ i.val),le_rfl⟩
  have hpRight : p ∈ (C.comparisons right).map.source := by
    rw [C.source_band right]
    change μ p generatorModel ∈ C.domain right
    rw [hp]
    apply C.closed_cell right
    change C.mesh (i.val+1) ∈ Icc (C.mesh (i.val+1)) (C.mesh (i.val+1+1))
    exact ⟨le_rfl,C.strictMono_mesh.monotone (Nat.le_succ (i.val+1))⟩
  letI : CompactSpace (OrbitQuotient a b) := actualIntervalModel_compact hab
  letI : T2Space (OrbitQuotient a b) := actualIntervalModel_t2 hab
  letI : ConnectedSpace (OrbitQuotient a b) := actualIntervalModel_connected hab
  let χ := residualSmoothAction (a := a) (b := b)
  have hEffN : χ.IsEffective := by
    intro u hu
    apply residualAction_faithful hab
    funext y
    exact (hu y).trans (residualAction_one y).symm
  obtain ⟨J,hJ,hpJ,hBand,h,hh,hPhase⟩ :=
    exists_actual_comparison_transition_phase ψ χ η (actualQuotientSymplecticForm hab)
      μ (residualDualMoment a b) hm residualDualMoment_isMomentMap hη residualAction_isSymplectic hEff hEffN
      (C.comparisons left).map (C.comparisons right).map
      (C.comparisons left).smooth (C.comparisons right).smooth
      (C.comparisons left).source_saturated (C.comparisons right).source_saturated
      (C.comparisons left).equivariant (C.comparisons right).equivariant
      (C.comparisons left).moment (C.comparisons right).moment p hpLeft hpRight hpNon
  exact ⟨J,hJ,hp ▸ hpJ,hBand,h,hh,hPhase⟩

end CannasHarness.Chapter28ActualAdjacentComparisonPhases
