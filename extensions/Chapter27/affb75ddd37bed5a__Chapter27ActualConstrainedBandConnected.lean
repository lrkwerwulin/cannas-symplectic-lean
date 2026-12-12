import CannasHarness.Chapter27ActualOriginalRegularLeafConnectedLevels

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualRegularLeaf

variable {M Y : Type*} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace Y] [T2Space Y]

/-- Ambient connected closed band on a literal original constrained
leaf, assuming the already proved preconnected scalar levels on it.
The compact quotient proof is applied to the actual inherited subtype,
and the result is transported back to the original ambient set. -/
theorem actual_connected_constrained_height_band (P : M → Y) (hP : Continuous P)
    (f : M → ℝ) (hf : Continuous f) (ξ : Y)
    (hQ : IsConnected {p : M | P p=ξ})
    (hL : ∀ t : ℝ, IsPreconnected {p : M | P p=ξ ∧ f p=t})
    (p q : M) (hp : P p=ξ) (hq : P q=ξ) :
    IsConnected {x : M | P x=ξ ∧ f x∈Icc (min (f p) (f q)) (max (f p) (f q))} := by
  let Q := {x : M // P x=ξ}
  let g : Q → ℝ := fun x => f (x : M)
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp
    (isClosed_eq hP continuous_const).isCompact
  letI : ConnectedSpace Q := isConnected_iff_connectedSpace.mp hQ
  have hg : Continuous g := hf.comp continuous_subtype_val
  have H (s : Set ℝ) : (Subtype.val : Q → M) '' (g ⁻¹' s) = {x : M | P x=ξ ∧ f x∈s} := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · rintro ⟨hx,hfx⟩
      exact ⟨⟨x,hx⟩,hfx,rfl⟩
  have hF (t : ℝ) : IsPreconnected (g ⁻¹' ({t} : Set ℝ)) := by
    have hv : IsPreconnected {x : M | P x=ξ ∧ f x∈({t} : Set ℝ)} := by
      simpa only [mem_singleton_iff] using hL t
    have hp : IsPreconnected ((Subtype.val : Q → M) '' (g ⁻¹' ({t} : Set ℝ))) := (H {t}).symm ▸ hv
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp hp
  have pR : f p∈range g := ⟨⟨p,hp⟩,rfl⟩
  have qR : f q∈range g := ⟨⟨q,hq⟩,rfl⟩
  let a := min (f p) (f q)
  let b := max (f p) (f q)
  have hA : a∈range g := by
    rcases le_total (f p) (f q) with h | h
    · simpa only [a,min_eq_left h] using pR
    · simpa only [a,min_eq_right h] using qR
  have hB : b∈range g := by
    rcases le_total (f p) (f q) with h | h
    · simpa only [b,max_eq_right h] using qR
    · simpa only [b,max_eq_left h] using pR
  have hAB : a≤b := (min_le_left _ _).trans (le_max_left _ _)
  have hI := actual_connected_level_range_closed_subband g hg hF a b hAB hA hB
  change IsConnected {x : M | P x=ξ ∧ f x∈Icc a b}
  exact H (Icc a b) ▸ hI.image (Subtype.val : Q → M) continuous_subtype_val.continuousOn

#print axioms actual_connected_constrained_height_band
end CannasHarness.Smooth.Ch27HigherRank
