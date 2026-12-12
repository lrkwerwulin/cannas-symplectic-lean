import CannasHarness.Chapter27ActualInheritedSignedLeafChart
import CannasHarness.Chapter27ActualInheritedRegularHeightLeafChart
import CannasHarness.Chapter27ActualHeightMeshConnectedFibers

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf
open Ch27OriginalLevelGerms Ch27ActualRegularChart Ch27CriticalSlices Ch27ActualFiniteLevelStack Ch27ActualLevelGluing

variable {Q : Type*} [TopologicalSpace Q]

/-- Either actual local height model on the genuine inherited fibre
supplies controlled path-connected local level slices and exact
available sides. This is a topological theorem, not a use of the
original circle-connectedness theorem on an unproved action on Q. -/
theorem actual_inherited_height_chart_has_controlled_germs
    (f : Q → ℝ) (p : Q)
    (h : HasInheritedSignedHeightChart f p ∨ HasInheritedRegularHeightChart f p)
    (A : Set Q) (hA : IsOpen A) (hpA : p∈A) :
    ActualLocalLevelGerm f (f p) p A := by
  rcases h with h | h
  · obtain ⟨_K,Wm,Wp,_aK,_am,_ap,_sK,_sm,_sp,fdm,fdp,hNm,hNp,e,hps,he0,heq⟩ := h
    letI : FiniteDimensional ℝ Wm := fdm
    letI : FiniteDimensional ℝ Wp := fdp
    have hL := actual_native_signed_lower_flag_every_level_point f (f p) e heq p hps rfl
    have hR := actual_native_signed_upper_flag_every_level_point f (f p) e heq p hps rfl
    have hS (q : Q) (hq : q∈e.source) (hfq : f q=f p) :
        actualLevelSideProfile f (f p) q = actualLevelSideProfile f (f p) p :=
      Prod.ext (propext ((actual_native_signed_lower_flag_every_level_point f (f p) e heq q hq hfq).trans hL.symm))
        (propext ((actual_native_signed_upper_flag_every_level_point f (f p) e heq q hq hfq).trans hR.symm))
    obtain ⟨W,hW,hWp,hWA,δ,hδ,H⟩ := actual_native_signed_chart_box_level_topology
      f p e hps he0 heq hNm hNp (A∩e.source) (hA.inter e.open_source) ⟨hpA,hps⟩
    refine ⟨W,hW,hWp,fun _ hq => (hWA hq).1,?_,δ,hδ,?_⟩
    · intro q hq
      exact hS q (hWA hq.1).2 (mem_singleton_iff.mp hq.2)
    · intro t ht
      obtain ⟨hC,hE⟩ := H t ht
      refine ⟨hC,?_⟩
      exact hE.trans (by simp only [actualLevelSideProfile,hL,hR])
  · obtain ⟨_K,_aK,_sK,e,he,h0,heq⟩ := h
    obtain ⟨W,hW,hWp,hWA,hWs,δ,hδ,H⟩ := actual_projection_chart_path_slices f p e he h0 heq A hA hpA
    have hBoth (q : Q) (hq : q∈W) :=
      actual_projection_chart_both_sides f (f p) e heq q (hWs hq)
    have hp' := hBoth p hWp
    refine ⟨W,hW,hWp,hWA,?_,δ,hδ,?_⟩
    · intro q hq
      have hq' : f q=f p := mem_singleton_iff.mp hq.2
      have hb : q ∈ closure {x : Q | f x < f p} ∧ q ∈ closure {x : Q | f p < f x} := by
        simpa only [hq'] using hBoth q hq.1
      exact Prod.ext (propext (iff_of_true hb.1 hp'.1)) (propext (iff_of_true hb.2 hp'.2))
    · intro t ht
      have hP := H t ht
      refine ⟨Or.inr hP,iff_of_true hP.nonempty ?_⟩
      rcases lt_trichotomy t (f p) with hlt | heq' | hgt
      · exact Or.inr (Or.inl ⟨hlt,hp'.1⟩)
      · exact Or.inl heq'
      · exact Or.inr (Or.inr ⟨hgt,hp'.2⟩)

/-- Generic compact connected inherited source with the actual regular
or actual no-index-one signed model at every point. Connected levels
are a conclusion of the finite closed-layer proof, no unverified
Morse-theoretic globalization or connected-fibre witness. -/
theorem actual_compact_inherited_signed_or_regular_levels_connected
    [CompactSpace Q] [T2Space Q] [ConnectedSpace Q] (f : Q → ℝ) (hf : Continuous f)
    (hChart : ∀ p : Q, HasInheritedSignedHeightChart f p ∨ HasInheritedRegularHeightChart f p) :
    ∀ t : ℝ, IsPreconnected (f ⁻¹' ({t} : Set ℝ)) := by
  apply actual_compact_centered_layers_force_connected_fibers f hf
  intro t
  let K := f ⁻¹' ({t} : Set ℝ)
  have hKG (q : Q) (hqt : f q=t) (A : Set Q) (hA : IsOpen A) (hqA : q∈A) :
      ActualLocalLevelGerm f t q A := by
    rw [← hqt]
    exact actual_inherited_height_chart_has_controlled_germs f q (hChart q) A hA hqA
  have hFinite : Finite (ConnectedComponents K) := by
    apply (actual_closed_fiber_finite_clopen_components K (isClosed_singleton.preimage hf) ?_).1
    intro q hq A hA hqA
    obtain ⟨W,hW,hqW,hWA,_he,δ,hδ,H⟩ := hKG q (mem_singleton_iff.mp hq) A hA hqA
    obtain ⟨hE,_hN⟩ := H t (by simpa only [sub_self,abs_zero] using hδ)
    refine ⟨W,hW,hqW,hWA,?_⟩
    rcases hE with hz | hpc
    · have hne : q∈W∩K := ⟨hqW,hq⟩
      rw [show W∩K=∅ from hz] at hne
      exact False.elim hne
    · exact hpc
  letI := hFinite
  have hCross := actual_compact_controlled_germs_give_level_crossing f hf t hKG
  obtain ⟨ε,hε,H⟩ := actual_crossing_has_connected_closed_layers f hf t hCross
  refine ⟨ε/2,by positivity,H (t-ε/2) (t+ε/2) ?_ ?_ ?_ ?_⟩ <;> linarith

#print axioms actual_inherited_height_chart_has_controlled_germs
#print axioms actual_compact_inherited_signed_or_regular_levels_connected
end CannasHarness.Smooth.Ch27ActualRegularLeaf
