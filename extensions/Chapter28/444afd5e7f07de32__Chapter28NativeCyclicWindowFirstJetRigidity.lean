import CannasHarness.Chapter28NativeCyclicInvariantFixedWindow
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicWindowFirstJetRigidity
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeCyclicInvariantFixedWindow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)

def nativeCyclicFixedSet (f : M → M) : Set M := {p | f p = p}

/-- If the true fixed locus has an open patch in this very window,
the fixed subspace of the actual jet contains its open chart image. -/
theorem actualCyclicFixedWindow_jet_eq_one_of_open_fixed_patch (f : M → M) (m : ℕ) (p : M)
    (W : ActualCyclicFixedWindow (E:=E) f m p)
    (U : Set M) (hU : IsOpen U) (hne : U.Nonempty)
    (hUS : U ⊆ W.chart.source) (hUF : U ⊆ nativeCyclicFixedSet f) :
    nativeCyclicJet (E:=E) f p = 1 := by
  let A := nativeCyclicJet (E:=E) f p
  let K := (A-1).ker
  let V := W.chart '' U
  have hVo : IsOpen V := W.chart.isOpen_image_of_subset_source hU hUS
  have hV : V ⊆ (K : Set E) := by
    rintro _ ⟨q,hq,rfl⟩
    have he : A (W.chart q) = W.chart q :=
      (actualCyclicFixedWindow_iff f m p W (hUS hq)).mp (hUF hq)
    change A (W.chart q) - W.chart q = 0
    exact sub_eq_zero.mpr he
  have hKi : (interior (K : Set E)).Nonempty :=
    (hne.image W.chart).mono (interior_maximal hV hVo)
  have hK : K = ⊤ := K.eq_top_of_nonempty_interior' hKi
  apply ContinuousLinearMap.ext
  intro v
  have hv : v ∈ K := hK.symm ▸ Submodule.mem_top
  change A v - v = 0 at hv
  exact sub_eq_zero.mp hv

theorem actualCyclicFixedWindow_source_fixed_of_jet_eq_one (f : M → M) (m : ℕ) (p : M)
    (W : ActualCyclicFixedWindow (E:=E) f m p) (hA : nativeCyclicJet (E:=E) f p = 1) :
    W.chart.source ⊆ nativeCyclicFixedSet f := by
  intro q hq
  change f q = q
  apply (actualCyclicFixedWindow_iff f m p W hq).mpr
  calc
    nativeCyclicJet f p (W.chart q) = (1 : E →L[ℝ] E) (W.chart q) :=
      congrArg (fun L : E →L[ℝ] E ↦ L (W.chart q)) hA
    _ = W.chart q := rfl

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [CompleteSpace E] [T2Space M]

/-- Corollary of all-jet cyclic fixed-window geometry. A closure
point of the interior has an open fixed patch in its actual chart.
No continuity of coordinate manifold derivatives is used. -/
theorem nativeCyclicFixedInteriorClosed_via_actual_windows
    (f : M → M) (hf : ContMDiff I I ∞ f) (m : ℕ) (hm : 0 < m) (hfm : f^[m] = id) :
    IsClosed (interior (nativeCyclicFixedSet f)) := by
  let S := nativeCyclicFixedSet f
  have hS : IsClosed S := isClosed_eq hf.continuous continuous_id
  apply isClosed_of_closure_subset
  intro p hp
  have hpF : f p = p := (closure_minimal interior_subset hS) hp
  obtain ⟨W⟩ := exists_actualCyclicFixedWindow f hf m hm hfm p hpF
  let U := W.chart.source ∩ interior S
  have hU : IsOpen U := W.chart.open_source.inter isOpen_interior
  have hne : U.Nonempty :=
    mem_closure_iff_nhds.mp hp _ (W.chart.open_source.mem_nhds W.center_mem)
  have hA : nativeCyclicJet (E:=E) f p = 1 :=
    actualCyclicFixedWindow_jet_eq_one_of_open_fixed_patch f m p W U hU hne
      inter_subset_left (fun _ hq ↦ interior_subset hq.2)
  exact (interior_maximal (actualCyclicFixedWindow_source_fixed_of_jet_eq_one f m p W hA)
    W.chart.open_source) W.center_mem

variable [PreconnectedSpace M]

/-- Connected identity-jet rigidity, derived solely from the geometry
of the full cyclic fixed windows. The finite-dimensional identity
conclusion is historical; this corollary also works in the complete
real normed model used by the chart construction. -/
theorem nativeCyclic_eq_id_of_identity_jet_via_actual_windows
    (f : M → M) (hf : ContMDiff I I ∞ f) (m : ℕ) (hm : 0 < m) (hfm : f^[m] = id)
    (p : M) (hp : f p = p) (hA : nativeCyclicJet (E:=E) f p = 1) : f = id := by
  obtain ⟨W⟩ := exists_actualCyclicFixedWindow f hf m hm hfm p hp
  have hpI : p ∈ interior (nativeCyclicFixedSet f) :=
    (interior_maximal (actualCyclicFixedWindow_source_fixed_of_jet_eq_one f m p W hA)
      W.chart.open_source) W.center_mem
  have ho : IsClopen (interior (nativeCyclicFixedSet f)) :=
    ⟨nativeCyclicFixedInteriorClosed_via_actual_windows f hf m hm hfm,isOpen_interior⟩
  have he := ho.eq_univ ⟨p,hpI⟩
  funext q
  have hi : q ∈ interior (nativeCyclicFixedSet f) := by rw [he]; exact mem_univ _
  exact (show q ∈ nativeCyclicFixedSet f from interior_subset hi)

#print axioms actualCyclicFixedWindow_jet_eq_one_of_open_fixed_patch
#print axioms nativeCyclicFixedInteriorClosed_via_actual_windows
#print axioms nativeCyclic_eq_id_of_identity_jet_via_actual_windows
end CannasHarness.Chapter28NativeCyclicWindowFirstJetRigidity
