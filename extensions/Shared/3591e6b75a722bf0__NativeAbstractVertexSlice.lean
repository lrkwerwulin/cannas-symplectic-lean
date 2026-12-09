import CannasHarness.NativeAbstractPolytopeCone
import CannasHarness.NativeNormalizedConeSlice
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

set_option autoImplicit false

noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vertex of the convex hull of a finite set admits a continuous linear
functional strictly increasing from it to every other generator. -/
theorem nativeVertex_exists_height (s : Finset E) (p : E)
    (hp : p ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ) :
    ∃ f : E →L[ℝ] ℝ, ∀ q ∈ s, q ≠ p → 0 < f (q - p) := by
  classical
  let t := convexHull ℝ (s.erase p : Set E)
  have ht : p ∉ t := by
    have ha := ((convex_convexHull ℝ (s : Set E)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).mp hp
    apply fun h ↦ ha.2 (convexHull_mono ?_ h)
    intro q hq
    exact ⟨subset_convexHull ℝ _ ((Finset.mem_erase.mp hq).2),
      by simpa only [Set.mem_singleton_iff] using (Finset.mem_erase.mp hq).1⟩
  have hc : IsCompact t := (s.erase p).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f, u, hpu, hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (s.erase p : Set E)) hc.isClosed ht
  refine ⟨f, fun q hq hneq ↦ ?_⟩
  rw [map_sub]
  exact sub_pos.mpr (hpu.trans (hu q (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hneq,hq⟩))))

/-- A concrete convex hull describes the normalized vertex cone of the
abstract polytope, without assuming facet equations. -/
theorem nativeVertex_tangent_slice_eq (s : Finset E) (p : E)
    (hp : p ∈ convexHull ℝ (s : Set E))
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ q ∈ s, q ≠ p → 0 < f (q - p)) :
    {w | w ∈ nativePolytopeTangentDirections (convexHull ℝ (s : Set E)) p ∧ f w = 1} =
      convexHull ℝ {w | ∃ q ∈ s, q ≠ p ∧ (f (q - p))⁻¹ • (q - p) = w} := by
  classical
  let t := s.erase p
  let v (i : t) : E := i.val - p
  have hρ (a : E → ℝ) : ∑ q ∈ s, a q • (q - p) = ∑ i : t, a i.val • v i := by
    change (∑ q ∈ s, a q • (q - p)) = ∑ i : t, a i.val • (i.val - p)
    rw [Finset.univ_eq_attach, Finset.sum_attach t (fun q : E ↦ a q • (q - p))]
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro q hq hnot
    have hqp : q = p := by
      by_contra h
      exact hnot (Finset.mem_erase.mpr ⟨h,hq⟩)
    simp [hqp]
  have hv (i : t) : 0 < f (v i) := by
    have h := Finset.mem_erase.mp i.property
    exact hf _ h.2 h.1
  have hr : (Set.range fun i : t ↦ (f (v i))⁻¹ • v i) =
      {w | ∃ q ∈ s, q ≠ p ∧ (f (q - p))⁻¹ • (q - p) = w} := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      have hi := Finset.mem_erase.mp i.property
      exact ⟨i.val, hi.2, hi.1, rfl⟩
    · rintro ⟨q, hq, hne, rfl⟩
      exact ⟨⟨q, Finset.mem_erase.mpr ⟨hne,hq⟩⟩, rfl⟩
  rw [← hr, ← nativeConeSlice_eq_convexHull_normalized v f hv]
  ext w
  change (_ ∧ f w = 1) ↔ (_ ∧ f w = 1)
  rw [nativePolytopeTangentDirections_iff_nonneg_sum s p w hp]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨a,ha,hw⟩
    exact ⟨fun i ↦ a i.val, fun i ↦ ha _ (Finset.mem_erase.mp i.property).2, (hρ a).symm.trans hw⟩
  · rintro ⟨a,ha,hw⟩
    let b (q : E) : ℝ := if h : q ∈ t then a ⟨q,h⟩ else 0
    have hb (q : E) : 0 ≤ b q := by
      by_cases h : q ∈ t
      · simpa [b,h] using ha ⟨q,h⟩
      · simp [b,h]
    refine ⟨b, fun q _ ↦ hb q, (hρ b).trans ?_⟩
    simpa [b] using hw

end CannasHarness.Delzant
