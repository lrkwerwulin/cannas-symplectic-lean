import CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookUnitNativePeriodJet
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas

variable {n : ℕ}
local notation "D" => (Fin n → ℝ)
local notation "T" => ActualBookUnitTorus n
local notation "I" => 𝓘(ℝ,D)
local notation "π" => actualBookUnitTimeParameter n
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
local instance : IsManifold I ∞ T := actualBookUnitTorus_isManifold n

theorem actualBookUnitWindow_forward_contMDiffOn (a : D) :
    ContMDiffOn I I ∞ (actualBookUnitWindow a) (actualBookUnitWindow a).source :=
  contMDiffOn_symm_of_mem_maximalAtlas
    (subset_maximalAtlas (actualBookUnitTorusWindow_mem_atlas a))

theorem actualBookUnitWindow_inverse_contMDiffOn (a : D) :
    ContMDiffOn I I ∞ (actualBookUnitWindow a).symm (actualBookUnitWindow a).target :=
  contMDiffOn_of_mem_maximalAtlas
    (subset_maximalAtlas (actualBookUnitTorusWindow_mem_atlas a))

theorem actualBookUnitTimeParameter_contMDiff : ContMDiff I I ∞ (π : D → T) := by
  intro v
  let a : D := fun j ↦ v j - 1/2
  have hv : v ∈ (actualBookUnitWindow a).source := actualBookUnitWindow_source_center v
  have h : ContMDiffOn I I ∞ (π : D → T) (actualBookUnitWindow a).source :=
    (actualBookUnitWindow_forward_contMDiffOn a).congr
      (fun _ _ ↦ (actualBookUnitWindow_apply a _).symm)
  exact (h v hv).contMDiffAt ((actualBookUnitWindow a).open_source.mem_nhds hv)

theorem actualBookUnitTimeParameter_inverse_rep (a : D) {g : T}
    (hg : g ∈ (actualBookUnitWindow a).target) :
    π ((actualBookUnitWindow a).symm g) = g := by
  rw [← actualBookUnitWindow_apply a, (actualBookUnitWindow a).right_inv hg]

/-- A function out of the actual book torus is smooth precisely
when its pullback to the real clock is smooth. The reverse
direction uses actual local representatives of the same atlas. -/
theorem actualBookUnitTimeParameter_contMDiff_iff {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] (f : T → N) :
    ContMDiff I J ∞ (f ∘ π) ↔ ContMDiff I J ∞ f := by
  refine ⟨?_, fun h ↦ h.comp actualBookUnitTimeParameter_contMDiff⟩
  intro h g
  let a := actualBookUnitWindowCenter g
  have hg : g ∈ (actualBookUnitWindow a).target := actualBookUnitWindowCenter_mem g
  have hh : ContMDiffOn I J ∞ f (actualBookUnitWindow a).target :=
    (h.comp_contMDiffOn (actualBookUnitWindow_inverse_contMDiffOn a)).congr
      (fun z hz ↦ congrArg f (actualBookUnitTimeParameter_inverse_rep a hz).symm)
  exact (hh g hg).contMDiffAt ((actualBookUnitWindow a).open_target.mem_nhds hg)

/-- In the preferred native chart, the actual period map is locally
one firm integral translation, including across the real origin. -/
theorem actualBookUnitTimeParameter_chartAt_eventually_translation (v : D) :
    ∃ k : Fin n → ℤ, (chartAt D (π v) ∘ (π : D → T)) =ᶠ[𝓝 v]
      (fun u : D ↦ u + actualBookIntegralLieEmbedding n k) := by
  let a : D := fun j ↦ v j - 1/2
  let b := actualBookUnitWindowCenter (π v)
  have hv : v ∈ (actualBookUnitWindow a).source := actualBookUnitWindow_source_center v
  have ht : v ∈ ((actualBookUnitWindow a).trans (actualBookUnitWindow b).symm).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hv, by
      change actualBookUnitWindow a v ∈ (actualBookUnitWindow b).target
      rw [actualBookUnitWindow_apply]
      exact actualBookUnitWindowCenter_mem (π v)⟩
  obtain ⟨k, hk⟩ := actualBookUnitWindow_transition_local_translation a b ht
  exact ⟨k, hk⟩

theorem actualBookUnitTimeParameter_hasMFDerivAt (v : D) :
    HasMFDerivAt I I (π : D → T) v (ContinuousLinearMap.id ℝ D) := by
  obtain ⟨k, hk⟩ := actualBookUnitTimeParameter_chartAt_eventually_translation v
  have hc : HasFDerivAt (chartAt D (π v) ∘ (π : D → T)) (ContinuousLinearMap.id ℝ D) v :=
    ((hasFDerivAt_id v).add_const (actualBookIntegralLieEmbedding n k)).congr_of_eventuallyEq hk
  refine ⟨actualBookUnitTimeParameter_contMDiff.continuous.continuousAt, ?_⟩
  have hw : writtenInExtChartAt I I v (π : D → T) = (chartAt D (π v) ∘ (π : D → T)) := by
    rw [writtenInExtChartAt,extChartAt_model_space_eq_id,extChartAt_coe]
    rfl
  have hx : extChartAt I v v = v := rfl
  have hr : range I = (univ : Set D) := range_id
  rw [hw,hx,hr,hasFDerivWithinAt_univ]
  exact hc

theorem actualBookUnitTimeParameter_mfderiv (v : D) :
    mfderiv I I (π : D → T) v = ContinuousLinearMap.id ℝ D :=
  (actualBookUnitTimeParameter_hasMFDerivAt v).mfderiv

#print axioms actualBookUnitTimeParameter_contMDiff
#print axioms actualBookUnitTimeParameter_contMDiff_iff
#print axioms actualBookUnitTimeParameter_chartAt_eventually_translation
#print axioms actualBookUnitTimeParameter_hasMFDerivAt
#print axioms actualBookUnitTimeParameter_mfderiv
end CannasHarness.Chapter28ActualBookUnitNativePeriodJet
