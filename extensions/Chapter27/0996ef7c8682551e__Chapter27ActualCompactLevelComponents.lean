import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5600000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27ActualRegularChart

variable {M : Type*} [TopologicalSpace M]

/-- Actual inherited locally connected topology on the given subset,
from true ambient arbitrarily small open sets with path-connected
relative slices. No extra topology on the fiber is introduced. -/
theorem actual_relative_path_basis_locallyConnected (K : Set M)
    (h : ∀ x∈K, ∀ A : Set M, IsOpen A → x∈A →
      ∃ W : Set M, IsOpen W ∧ x∈W ∧ W⊆A ∧ IsPathConnected (W ∩ K)) :
    LocallyConnectedSpace K := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  rintro ⟨x,hx⟩ U hU
  rw [nhds_subtype_eq_comap,Filter.mem_comap] at hU
  obtain ⟨B,hB,hBU⟩ := hU
  obtain ⟨A,hAB,hA,hxA⟩ := mem_nhds_iff.mp hB
  obtain ⟨W,hW,hxW,hWA,hpath⟩ := h x hx A hA hxA
  let V : Set K := Subtype.val ⁻¹' W
  have hsub : V ⊆ U := fun _ hy => hBU (hAB (hWA hy))
  have hWk : IsPathConnected ((Subtype.val : K → M) ⁻¹' (W ∩ K)) :=
    hpath.preimage_coe inter_subset_right
  have hWk' : (Subtype.val : K → M) ⁻¹' (W ∩ K) = V := by
    ext y
    exact ⟨fun hy => hy.1,fun hy => ⟨hy,y.2⟩⟩
  rw [hWk'] at hWk
  exact ⟨V,hsub,hW.preimage continuous_subtype_val,hxW,hWk.isConnected⟩

/-- Actual finite set of connected components of a compact level,
and each is clopen in its ORIGINAL inherited level topology.
The actual local relative paths are the sole local hypothesis. -/
theorem actual_closed_fiber_finite_clopen_components [CompactSpace M] (K : Set M)
    (hK : IsClosed K)
    (h : ∀ x∈K, ∀ A : Set M, IsOpen A → x∈A →
      ∃ W : Set M, IsOpen W ∧ x∈W ∧ W⊆A ∧ IsPathConnected (W ∩ K)) :
    Finite (ConnectedComponents K) ∧ ∀ x : K, IsClopen (connectedComponent x) := by
  letI : LocallyConnectedSpace K := actual_relative_path_basis_locallyConnected K h
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact ⟨inferInstance,fun _ => isClopen_connectedComponent⟩

/-- Properness/compactness bridge: actual neighborhoods covering the
whole level also contain the whole inverse image of one genuine open
height window. No side connectivity or extension witness used. -/
theorem actual_compact_level_capture_window [CompactSpace M] (f : M → ℝ) (hf : Continuous f)
    (c : ℝ) (O : Set M) (hO : IsOpen O) (hcover : f ⁻¹' ({c} : Set ℝ) ⊆ O) :
    ∃ δ>0, f ⁻¹' Ioo (c-δ) (c+δ) ⊆ O := by
  let J := f '' Oᶜ
  have hJ : IsClosed J := (hO.isClosed_compl.isCompact.image hf).isClosed
  have hc : c ∈ Jᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (hcover (mem_singleton_iff.mpr he))
  obtain ⟨δ,hδ,hW⟩ := Metric.isOpen_iff.mp hJ.isOpen_compl c hc
  refine ⟨δ,hδ,?_⟩
  intro x hx
  by_contra hn
  have hW' : f x ∈ ball c δ := by
    change f x ∈ Ioo (c-δ) (c+δ) at hx
    rwa [Real.ball_eq_Ioo]
  exact hW hW' ⟨x,hn,rfl⟩

#print axioms actual_relative_path_basis_locallyConnected
#print axioms actual_closed_fiber_finite_clopen_components
#print axioms actual_compact_level_capture_window
end CannasHarness.Smooth.Ch27ActualRegularChart
