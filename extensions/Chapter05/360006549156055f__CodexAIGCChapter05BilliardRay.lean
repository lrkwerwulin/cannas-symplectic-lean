import CannasHarness.CodexAIGCChapter05BilliardPhaseMap

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace Topology
open Set Filter

namespace CannasHarness.Smooth.Ch05Billiard

/-- The positively parametrized Euclidean flight line; the speed need not be
normalized for the convex geometry of the hit. -/
def flightRay (p u : Plane) (t : ℝ) : Plane := p + t • u

theorem continuous_flightRay (p u : Plane) : Continuous (flightRay p u) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem flightRay_injective (p u : Plane) (hu : u ≠ 0) : Function.Injective (flightRay p u) := by
  intro s t h
  unfold flightRay at h
  have hs : s • u = t • u := add_left_cancel h
  have hst : (s - t) • u = 0 := by rw [sub_smul,hs,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hst).resolve_right hu)

/-- On a closed bounded strictly convex table, if any positive time belongs to
the table, the whole positive flight has precisely one boundary hit. The
positive ray intersection is exactly the closed interval to that hit. -/
theorem positiveFlight_unique_boundaryHit
    (K : Set Plane) (hK : IsClosed K) (hbK : Bornology.IsBounded K) (hcK : StrictConvex ℝ K)
    (p u : Plane) (hp : p ∈ frontier K) (hu : u ≠ 0)
    (henters : ∃ t : ℝ, 0 < t ∧ flightRay p u t ∈ K) :
    ∃ L : ℝ, 0 < L ∧ flightRay p u L ∈ frontier K ∧
      (∀ t ∈ Ioo 0 L, flightRay p u t ∈ interior K) ∧
      (∀ t : ℝ, (0 ≤ t ∧ flightRay p u t ∈ K) ↔ t ∈ Icc 0 L) ∧
      ∀ t > 0, (flightRay p u t ∈ frontier K ↔ t = L) := by
  let S := Ici (0 : ℝ) ∩ (flightRay p u) ⁻¹' K
  have hclosed : IsClosed S := isClosed_Ici.inter (hK.preimage (continuous_flightRay p u))
  obtain ⟨b,hb⟩ := hbK.exists_norm_le
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hupper : BddAbove S := by
    refine ⟨(b+‖p‖)/‖u‖,?_⟩
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htK : flightRay p u t ∈ K := ht.2
    have hnorm : ‖t • u‖ ≤ b+‖p‖ := by
      have he : t • u = flightRay p u t - p := by unfold flightRay; abel
      rw [he]
      exact (norm_sub_le _ _).trans (by gcongr; exact hb _ htK)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0] at hnorm
    exact (le_div_iff₀ hnu).mpr hnorm
  obtain ⟨t₀,ht₀,htK⟩ := henters
  have h₀ : t₀ ∈ S := ⟨ht₀.le,htK⟩
  let L := sSup S
  have hLS : L ∈ S := hclosed.csSup_mem ⟨t₀,h₀⟩ hupper
  have hL : 0 < L := ht₀.trans_le (le_csSup hupper h₀)
  have hLK : flightRay p u L ∈ K := hLS.2
  have hLi : flightRay p u L ∉ interior K := by
    intro hi
    have hn : ∀ᶠ t in 𝓝[>] L, flightRay p u t ∈ interior K :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_interior.preimage (continuous_flightRay p u)).mem_nhds hi)
    have hN : ∀ᶠ t in 𝓝[>] L, L < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hit⟩ := (hN.and hn).exists
    have hs : t ∈ S := ⟨hL.le.trans (le_of_lt ht),show flightRay p u t ∈ K from interior_subset hit⟩
    exact (not_lt_of_ge (le_csSup hupper hs)) ht
  have hLf : flightRay p u L ∈ frontier K :=
    ⟨hK.closure_eq.symm ▸ hLK,hLi⟩
  have hpK : p ∈ K := hK.closure_eq ▸ frontier_subset_closure hp
  have hneq : p ≠ flightRay p u L := by
    intro h
    have hz : flightRay p u 0 = p := by simp [flightRay]
    exact hL.ne' ((flightRay_injective p u hu) (h.symm.trans hz.symm))
  have hmid : ∀ t ∈ Ioo 0 L, flightRay p u t ∈ interior K := by
    intro t ht
    have hq : t/L ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht.1 hL,(div_lt_iff₀ hL).mpr (by simpa using ht.2)⟩
    have he : flightRay p u t = AffineMap.lineMap p (flightRay p u L) (t/L) := by
      simp only [AffineMap.lineMap_apply_module,flightRay,smul_add,smul_smul]
      have heq : t / L * L = t := div_mul_cancel₀ _ hL.ne'
      rw [heq]
      module
    rw [he]
    exact hcK.openSegment_subset hpK hLK hneq (lineMap_mem_openSegment ℝ _ _ hq)
  refine ⟨L,hL,hLf,hmid,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨ht,htK⟩
      exact ⟨ht,le_csSup hupper (show t ∈ S from ⟨ht,htK⟩)⟩
    · intro ht
      refine ⟨ht.1,?_⟩
      rcases eq_or_lt_of_le ht.1 with he|he
      · subst t; simpa [flightRay] using hpK
      rcases eq_or_lt_of_le ht.2 with htL|htL
      · simpa [htL] using hLK
      exact interior_subset (hmid t ⟨he,htL⟩)
  · intro t ht
    constructor
    · intro htf
      have htK : flightRay p u t ∈ K := hK.closure_eq ▸ frontier_subset_closure htf
      have htL : t ≤ L := le_csSup hupper (show t ∈ S from ⟨ht.le,htK⟩)
      exact htL.eq_or_lt.resolve_right fun hlt ↦
        (Set.disjoint_left.mp disjoint_interior_frontier (hmid t ⟨ht,hlt⟩)) htf
    · rintro rfl
      exact hLf

end CannasHarness.Smooth.Ch05Billiard
