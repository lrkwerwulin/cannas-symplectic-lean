import CannasHarness.NativeAbstractEdgeRay
import Mathlib.Tactic.Module

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem nativeRadialDirection_step_shrink {K : Set E} (hK : Convex ℝ K)
    {p w : E} (hp : p ∈ K) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hrt : r ≤ t)
    (h : p + t • w ∈ K) : p + r • w ∈ K := by
  let c : ℝ := r / t
  have hc0 : 0 ≤ c := div_nonneg hr ht.le
  have hc1 : c ≤ 1 := (div_le_one ht).2 hrt
  have hsum : (1 - c) + c = 1 := sub_add_cancel _ _
  have hmem := hK hp h (sub_nonneg.mpr hc1) hc0 hsum
  have he : (1-c) • p + c • (p + t • w) = p + r • w := by
    rw [smul_add, ← add_assoc, ← add_smul, hsum, one_smul, smul_smul,
      div_mul_cancel₀ r ht.ne']
  exact he ▸ hmem

/-- The opposite direction: if the intersection with a height-one ray is
an extreme subset, then the ray direction is extreme in the radial slice. -/
theorem nativeExtreme_mem_radialSlice_of_forwardRay
    {K : Set E} (hK : Convex ℝ K) {p x : E} (hp : p ∈ K)
    (f : E →ₗ[ℝ] ℝ) (hx : x ∈ nativeRadialSlice K p f)
    (hF : IsExtreme ℝ K (nativeForwardRaySection K p x)) :
    x ∈ (nativeRadialSlice K p f).extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  intro u hu v hv hseg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
  have hu' : u ∈ nativePolytopeTangentDirections K p := hu.1
  have hv' : v ∈ nativePolytopeTangentDirections K p := hv.1
  obtain ⟨su,hsu,huK⟩ := hu'
  obtain ⟨sv,hsv,hvK⟩ := hv'
  let t := min su sv
  have ht : 0 < t := lt_min hsu hsv
  have hU : p + t • u ∈ K := nativeRadialDirection_step_shrink hK hp hsu ht.le (min_le_left _ _) huK
  have hV : p + t • v ∈ K := nativeRadialDirection_step_shrink hK hp hsv ht.le (min_le_right _ _) hvK
  have hc : a • (p + t • u) + b • (p + t • v) = p + t • x := by
    have hbase : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
    calc
      _ = (a • p + b • p) + t • (a • u + b • v) := by module
      _ = _ := by rw [hbase, he]
  have hw : p + t • x ∈ K := hc ▸ hK hU hV ha.le hb.le hab
  have hwF : p + t • x ∈ nativeForwardRaySection K p x := ⟨hw,t,ht.le,rfl⟩
  have hUF := hF.left_mem_of_mem_openSegment hU hV hwF
    (show p + t • x ∈ openSegment ℝ (p + t • u) (p + t • v) from ⟨a,b,ha,hb,hab,hc⟩)
  obtain ⟨c, -, hcx⟩ := hUF.2
  have huc : t • u = c • x := add_left_cancel hcx
  have hval := congrArg f huc
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu.2, hx.2, mul_one, mul_one] at hval
  rw [← hval] at huc
  exact (smul_right_injective E ht.ne') huc

/-- The radial and actual extreme-subset criteria agree for the nonzero
height-one directions of an abstract polytope. -/
theorem nativeForwardRay_isExtreme_iff_slice_extreme (s : Finset E) (p x : E)
    (hp : p ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ q ∈ s, q ≠ p → 0 < f (q - p))
    (hx : x ∈ nativeRadialSlice (convexHull ℝ (s : Set E)) p f) :
    IsExtreme ℝ (convexHull ℝ (s : Set E))
      (nativeForwardRaySection (convexHull ℝ (s : Set E)) p x) ↔
    x ∈ (nativeRadialSlice (convexHull ℝ (s : Set E)) p f).extremePoints ℝ :=
  ⟨nativeExtreme_mem_radialSlice_of_forwardRay (convex_convexHull ℝ (s : Set E)) hp.1 f hx,
    fun h ↦ (nativeForwardRaySection_edge s p x hp f hf h).2.1⟩

end CannasHarness.Delzant
