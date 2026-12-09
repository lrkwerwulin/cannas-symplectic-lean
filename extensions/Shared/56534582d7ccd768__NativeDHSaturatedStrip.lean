import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Instances.Real.Lemmas

/-! Cannas da Silva, pp.193–195, Lemma 30.6 and the transition to 30.7 and
the displayed full-neighborhood measure calculation. Properness of the
true moment map rules out remote excess components of a nearby level. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
noncomputable section
open Set Filter
open scoped Topology
namespace NativeDHSaturatedStrip

variable {M Z : Type*} [TopologicalSpace M] [TopologicalSpace Z]

private theorem symmetricIoo_subset_of_mem_nhds {U : Set ℝ} (h : U ∈ 𝓝 (0 : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ Ioo (-ε) ε ⊆ U := by
  obtain ⟨a,b,hab,hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  refine ⟨min (-a) b,lt_min (neg_pos.mpr hab.1) hab.2,?_⟩
  intro t ht
  apply hU
  have hl : a ≤ -min (-a) b := by simpa using neg_le_neg (min_le_left (-a) b)
  exact ⟨hl.trans_lt ht.1,ht.2.trans_le (min_le_right (-a) b)⟩

/-- A neighborhood of the complete zero fiber of a proper moment map
contains the inverse image of some symmetric interval about zero. -/
theorem proper_moment_preimage_strip (μ : M → ℝ) (hμ : IsProperMap μ)
    (U : Set M) (hU : IsOpen U) (h0 : μ ⁻¹' {0} ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ μ ⁻¹' Ioo (-ε) ε ⊆ U := by
  have hc : IsClosed (μ '' Uᶜ) := hμ.isClosedMap _ hU.isClosed_compl
  have hz : (0 : ℝ) ∈ (μ '' Uᶜ)ᶜ := by
    rintro ⟨x,hx,hx0⟩
    exact hx (h0 (show μ x ∈ ({0} : Set ℝ) from hx0))
  obtain ⟨ε,hε,ht⟩ := symmetricIoo_subset_of_mem_nhds (hc.isOpen_compl.mem_nhds hz)
  refine ⟨ε,hε,?_⟩
  intro x hx
  by_contra hxn
  exact ht hx ⟨x,hxn,rfl⟩

/-- Compactness of the actual central level gives a single target strip
contained in the collar chart, not a point-dependent strip. -/
theorem compact_zeroSection_strip [CompactSpace Z]
    (V : Set (Z × ℝ)) (hV : IsOpen V) (h0 : ∀ z : Z, (z,0) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ (univ : Set Z) ×ˢ Ioo (-ε) ε ⊆ V := by
  have hsub : (univ : Set Z) ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    have ht' : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact h0 z
  obtain ⟨U,W,_,hW,hU,h0W,hUW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hsub
  obtain ⟨ε,hε,ht⟩ := symmetricIoo_subset_of_mem_nhds
    (hW.mem_nhds (h0W (mem_singleton (0 : ℝ))))
  refine ⟨ε,hε,?_⟩
  intro q hq
  exact hUW ⟨hU (mem_univ q.1),ht hq.2⟩

/-- The local moment-preserving homeomorphism extends by restriction to
the full saturated ambient strip; source and target are exact sets. -/
theorem restrict_to_saturated_strip [CompactSpace Z]
    (μ : M → ℝ) (hμ : IsProperMap μ) (e : OpenPartialHomeomorph M (Z × ℝ))
    (hS : μ ⁻¹' {0} ⊆ e.source) (hT : ∀ z : Z, (z,0) ∈ e.target)
    (hMom : ∀ x ∈ e.source, (e x).2 = μ x) :
    ∃ (ε : ℝ) (e' : OpenPartialHomeomorph M (Z × ℝ)), 0 < ε ∧
      e'.source = μ ⁻¹' Ioo (-ε) ε ∧ e'.target = (univ : Set Z) ×ˢ Ioo (-ε) ε ∧
      (∀ x : M, e' x = e x) ∧ ∀ x ∈ e'.source, (e' x).2 = μ x := by
  obtain ⟨a,ha,hsa⟩ := proper_moment_preimage_strip μ hμ e.source e.open_source hS
  obtain ⟨b,hb,htb⟩ := compact_zeroSection_strip e.target e.open_target hT
  let ε := min a b
  let S := μ ⁻¹' Ioo (-ε) ε
  let T := (univ : Set Z) ×ˢ Ioo (-ε) ε
  have hss : S ⊆ e.source := by
    intro x hx
    exact hsa ⟨(neg_le_neg (min_le_left a b)).trans_lt hx.1,
      hx.2.trans_le (min_le_left a b)⟩
  have htt : T ⊆ e.target := by
    intro q hq
    exact htb ⟨hq.1,(neg_le_neg (min_le_right a b)).trans_lt hq.2.1,
      hq.2.2.trans_le (min_le_right a b)⟩
  have him : e.IsImage S T := by
    intro x hx
    change (True ∧ (e x).2 ∈ Ioo (-ε) ε) ↔ μ x ∈ Ioo (-ε) ε
    rw [hMom x hx,true_and]
  have hopen : IsOpen (e.source ∩ S) :=
    e.open_source.inter (isOpen_Ioo.preimage hμ.continuous)
  let e' := him.restr hopen
  have hs' : e'.source = S := inter_eq_right.mpr hss
  have ht' : e'.target = T := inter_eq_right.mpr htt
  exact ⟨ε,e',lt_min ha hb,hs',ht',fun _ ↦ rfl,
    fun x hx ↦ hMom x (hss (show x ∈ S from hs' ▸ hx))⟩

end NativeDHSaturatedStrip
