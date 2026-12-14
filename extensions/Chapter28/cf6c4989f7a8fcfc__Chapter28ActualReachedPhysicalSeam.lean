import CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
import CannasHarness.Chapter28ActualConvexPhysicalCutTopology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualReachedPhysicalSeam
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualConvexPhysicalCutTopology

variable {E F M P G V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace V]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
variable {a : G → M → M} {b : G → P → P} {μ : M → V} {ν : P → V}
  {Ω : Form E M 2} {Λ : Form F P 2} {L R : Set V}

/-- A genuine reached target point picks the common original source
point by the first inverse. The second arrow at that same point
need not equal the first arrow, but has the identical physical value. -/
theorem actualSaturatedOverlap_commonPoint
    {e f : T}
    (he : ActualNativeSaturatedComparison a b μ ν Ω Λ L e)
    (hf : ActualNativeSaturatedComparison a b μ ν Ω Λ R f)
    {y : P} (hy : ν y ∈ L ∩ R) :
    e.symm y ∈ e.source ∩ f.source ∧
      e (e.symm y) = y ∧ μ (e.symm y) = ν y ∧
      f (e.symm y) ∈ f.target ∧ ν (f (e.symm y)) = ν y := by
  have hy' := (he.target_iff y).mpr hy.1
  have hν := he.inverse_moment y hy'
  have hex := e.map_target hy'
  have hR : μ (e.symm y) ∈ R := hν.symm ▸ hy.2
  have hfx := (hf.source_iff (e.symm y)).mpr hR
  exact ⟨⟨hex,hfx⟩,e.right_inv hy',hν,f.map_source hfx,(hf.physical_moment _ hfx).trans hν⟩

/-- Exactly the attained overlap is the moment image of the true
common source, including singular and boundary values. -/
theorem actualSaturatedOverlap_seam_image
    {e f : T}
    (he : ActualNativeSaturatedComparison a b μ ν Ω Λ L e)
    (hf : ActualNativeSaturatedComparison a b μ ν Ω Λ R f) :
    μ '' (e.source ∩ f.source) = range ν ∩ (L ∩ R) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hL : μ x ∈ L := (he.source_iff x).mp hx.1
    have hR : μ x ∈ R := (hf.source_iff x).mp hx.2
    exact ⟨⟨e x,he.physical_moment x hx.1⟩,⟨hL,hR⟩⟩
  · rintro ⟨⟨y,rfl⟩,hy⟩
    have h := actualSaturatedOverlap_commonPoint he hf hy
    exact ⟨e.symm y,h.1,h.2.2.1⟩

/-- Relative containment in the two physical windows already
implies containment of the entire attained cut in both target
domains. Points off the actual range are irrelevant. -/
theorem actualSaturatedOverlap_target_cut
    {e f : T}
    (he : ActualNativeSaturatedComparison a b μ ν Ω Λ L e)
    (hf : ActualNativeSaturatedComparison a b μ ν Ω Λ R f)
    {W : Set V} (hW : range ν ∩ W ⊆ L ∩ R) :
    ν ⁻¹' W ⊆ e.target ∩ f.target := by
  intro y hy
  have h : ν y ∈ L ∩ R := hW ⟨⟨y,rfl⟩,hy⟩
  exact ⟨(he.target_iff y).mpr h.1,(hf.target_iff y).mpr h.2⟩

/-- On a compact original target this closure condition is exactly
equivalent to a compact carrier for the attained original seam,
not just sufficient for an artificial model seam. -/
theorem actualSaturatedOverlap_compact_carrier_iff [CompactSpace P] [T2Space V]
    {e f : T} (hν : Continuous ν) (he : ActualNativeSaturatedComparison a b μ ν Ω Λ L e)
    (hf : ActualNativeSaturatedComparison a b μ ν Ω Λ R f) (W : Set V) :
    (∃ K : Set V, IsCompact K ∧ MapsTo μ (e.source ∩ f.source) K ∧ K ⊆ W) ↔
      closure (range ν ∩ (L ∩ R)) ⊆ W := by
  have hImg := actualSaturatedOverlap_seam_image he hf
  have hCar := actualCompactPhysicalSeam_carrier_iff
    (A := range ν ∩ (L ∩ R)) (W := W) (isCompact_range hν) inter_subset_left
  constructor
  · rintro ⟨K,hK,hS,hW⟩
    have hAK : μ '' (e.source ∩ f.source) ⊆ K := image_subset_iff.mpr hS
    rw [hImg] at hAK
    exact hCar.mp ⟨K,hK,hAK,hW⟩
  · intro hCl
    obtain ⟨K,hK,hAK,hW⟩ := hCar.mpr hCl
    rw [← hImg] at hAK
    exact ⟨K,hK,image_subset_iff.mp hAK,hW⟩

#print axioms actualSaturatedOverlap_commonPoint
#print axioms actualSaturatedOverlap_seam_image
#print axioms actualSaturatedOverlap_target_cut
#print axioms actualSaturatedOverlap_compact_carrier_iff
end CannasHarness.Chapter28ActualReachedPhysicalSeam
