import CannasHarness.Chapter23ActualAddCircleAtlas
import CannasHarness.Chapter28ActualBookUnitPeriodDualLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local notation "P" => AddCircle (1 : ℝ)
local notation "D" n => (Fin n → ℝ)
local notation "T" n => ActualBookUnitTorus n
local notation "I" n => 𝓘(ℝ,D n)

/-- Literal finite products of the actual open period-one real
windows, on the unchanged ambient torus appearing in the vertex proof. -/
def actualBookUnitWindow {n : ℕ} (a : D n) : OpenPartialHomeomorph (D n) (T n) :=
  OpenPartialHomeomorph.pi (fun j ↦ actualCircleWindow 1 zero_lt_one (a j))

theorem actualBookUnitWindow_apply {n : ℕ} (a v : D n) :
    actualBookUnitWindow a v = actualBookUnitTimeParameter n v := rfl

theorem actualBookUnitWindow_source_iff {n : ℕ} (a v : D n) :
    v ∈ (actualBookUnitWindow a).source ↔ ∀ j, v j ∈ Ioo (a j) (a j + 1) := by
  change (∀ j ∈ (univ : Set (Fin n)), v j ∈ Ioo (a j) (a j + 1)) ↔ _
  simp only [mem_univ,true_implies]

theorem actualBookUnitWindow_source_center {n : ℕ} (v : D n) :
    v ∈ (actualBookUnitWindow (fun j ↦ v j - 1 / 2)).source := by
  apply (actualBookUnitWindow_source_iff _ _).mpr
  intro j
  change v j - 1 / 2 < v j ∧ v j < v j - 1 / 2 + 1
  constructor <;> linarith

/-- One chosen literal real representative, not a global continuous
angle. It is used only to choose which genuine chart is preferred. -/
def actualBookUnitRealLift {n : ℕ} (g : T n) : D n :=
  fun j ↦ Quotient.out (Multiplicative.toAdd g j)

theorem actualBookUnitRealLift_rep {n : ℕ} (g : T n) :
    actualBookUnitTimeParameter n (actualBookUnitRealLift g) = g := by
  change (fun j ↦ ((Quotient.out (Multiplicative.toAdd g j) : ℝ) : P)) = Multiplicative.toAdd g
  funext j
  exact QuotientAddGroup.out_eq' _

def actualBookUnitWindowCenter {n : ℕ} (g : T n) : D n :=
  fun j ↦ actualBookUnitRealLift g j - 1/2

theorem actualBookUnitWindowCenter_mem {n : ℕ} (g : T n) :
    g ∈ (actualBookUnitWindow (actualBookUnitWindowCenter g)).target := by
  have h := (actualBookUnitWindow (actualBookUnitWindowCenter g)).map_source
    (actualBookUnitWindow_source_center (actualBookUnitRealLift g))
  simpa only [actualBookUnitWindow_apply,actualBookUnitRealLift_rep] using h

/-- On the true overlap of any two product windows, the real
coordinate change is locally translation by one integer vector. -/
theorem actualBookUnitWindow_transition_local_translation {n : ℕ} (a b : D n)
    {v : D n} (hv : v ∈ ((actualBookUnitWindow a).trans (actualBookUnitWindow b).symm).source) :
    ∃ k : Fin n → ℤ,
      (⇑((actualBookUnitWindow a).trans (actualBookUnitWindow b).symm)) =ᶠ[𝓝 v]
        (fun u : D n ↦ u + actualBookIntegralLieEmbedding n k) := by
  let A j := actualCircleWindow 1 zero_lt_one (a j)
  let B j := actualCircleWindow 1 zero_lt_one (b j)
  have hv' := hv
  rw [OpenPartialHomeomorph.trans_source] at hv'
  have hsrc (j : Fin n) : v j ∈ (A j).source := hv'.1 j (mem_univ _)
  have htgt (j : Fin n) : A j (v j) ∈ (B j).target := hv'.2 j (mem_univ _)
  have hτ (j : Fin n) : v j ∈ (actualCircleWindowTransition 1 zero_lt_one (a j) (b j)).source := by
    rw [actualCircleWindowTransition,OpenPartialHomeomorph.trans_source]
    exact ⟨hsrc j, htgt j⟩
  choose k hk using fun j ↦
    actualCircleWindowTransition_eventually_translation 1 zero_lt_one (a j) (b j) (hτ j)
  have hAll : ∀ᶠ u : D n in 𝓝 v, ∀ j : Fin n,
      actualCircleWindowTransition 1 zero_lt_one (a j) (b j) (u j) =
        u j + k j • (1 : ℝ) := by
    apply Filter.eventually_all.mpr
    intro j
    exact (continuous_apply j).continuousAt.tendsto.eventually (hk j)
  refine ⟨k, hAll.mono ?_⟩
  intro u hu
  funext j
  change (B j).symm (A j (u j)) = u j + (k j : ℝ)
  simpa only [actualCircleWindowTransition, OpenPartialHomeomorph.trans_apply, Int.smul_one_eq_cast] using hu j

@[reducible]
def actualBookUnitTorusChartedSpace (n : ℕ) : ChartedSpace (D n) (T n) where
  atlas := range fun a : D n ↦ (actualBookUnitWindow a).symm
  chartAt g := (actualBookUnitWindow (actualBookUnitWindowCenter g)).symm
  mem_chart_source := actualBookUnitWindowCenter_mem
  chart_mem_atlas g := ⟨actualBookUnitWindowCenter g, rfl⟩

theorem actualBookUnitTorusWindow_mem_atlas {n : ℕ} (a : D n) :
    letI := actualBookUnitTorusChartedSpace n
    (actualBookUnitWindow a).symm ∈ atlas (D n) (T n) := ⟨a, rfl⟩

theorem actualBookUnitTorus_isManifold (n : ℕ) :
    letI := actualBookUnitTorusChartedSpace n
    IsManifold (I n) ∞ (T n) := by
  letI := actualBookUnitTorusChartedSpace n
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ range (fun a : D n ↦ (actualBookUnitWindow a).symm) at he
  change f ∈ range (fun a : D n ↦ (actualBookUnitWindow a).symm) at hf
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := hf
  have h : ContDiffOn ℝ ∞ ((actualBookUnitWindow a).trans (actualBookUnitWindow b).symm)
      ((actualBookUnitWindow a).trans (actualBookUnitWindow b).symm).source := by
    intro v hv
    obtain ⟨k, hk⟩ := actualBookUnitWindow_transition_local_translation a b hv
    have hs : ContDiff ℝ ∞ (fun u : D n ↦ u + actualBookIntegralLieEmbedding n k) :=
      contDiff_id.add contDiff_const
    exact (hs.contDiffAt.congr_of_eventuallyEq hk).contDiffWithinAt
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Set.range_id,
    Set.preimage_id_eq,id_eq,Set.inter_univ,Function.id_comp,Function.comp_id,
    OpenPartialHomeomorph.symm_symm] using h

#print axioms actualBookUnitWindow_apply
#print axioms actualBookUnitWindow_transition_local_translation
#print axioms actualBookUnitRealLift_rep
#print axioms actualBookUnitTorus_isManifold
end CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
