import CannasHarness.NativeAbstractPolytopeCone
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem nativeRadialDirection_smul {K : Set E} {p w : E} (hp : p ∈ K)
    (hw : w ∈ nativePolytopeTangentDirections K p) (c : ℝ) (hc : 0 ≤ c) :
    c • w ∈ nativePolytopeTangentDirections K p := by
  by_cases h : c = 0
  · subst c
    exact ⟨1, one_pos, by simpa using hp⟩
  · obtain ⟨t, ht, hx⟩ := hw
    refine ⟨t / c, div_pos ht (lt_of_le_of_ne hc (Ne.symm h)), ?_⟩
    rwa [smul_smul, div_mul_cancel₀ _ h]

theorem nativeVertex_height_pos_of_direction (s : Finset E) (p w : E)
    (hp : p ∈ convexHull ℝ (s : Set E))
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ q ∈ s, q ≠ p → 0 < f (q - p))
    (hw : w ∈ nativePolytopeTangentDirections (convexHull ℝ (s : Set E)) p)
    (hn : w ≠ 0) : 0 < f w := by
  obtain ⟨a,ha,hsub⟩ := (nativePolytopeTangentDirections_iff_nonneg_sum s p w hp).mp hw
  have hmap : f w = ∑ q ∈ s, a q * f (q-p) := by
    rw [← hsub, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hterm (q : E) (hq : q ∈ s) : 0 ≤ a q * f (q-p) := by
    by_cases he : q = p
    · simp [he]
    · exact mul_nonneg (ha q hq) (hf q hq he).le
  apply lt_of_le_of_ne (hmap.symm ▸ Finset.sum_nonneg hterm)
  intro hh
  have hz : ∑ q ∈ s, a q * f (q-p) = 0 := hmap.symm.trans hh.symm
  refine hn (hsub.symm.trans (Finset.sum_eq_zero fun q hq ↦ ?_))
  by_cases he : q = p
  · simp [he]
  · have hq0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hz q hq
    have ha0 := (mul_eq_zero.mp hq0).resolve_right (hf q hq he).ne'
    simp [ha0]

def nativeRadialSlice (K : Set E) (p : E) (f : E →ₗ[ℝ] ℝ) : Set E :=
  {w | w ∈ nativePolytopeTangentDirections K p ∧ f w = 1}

def nativeForwardRaySection (K : Set E) (p x : E) : Set E :=
  K ∩ {q | ∃ t : ℝ, 0 ≤ t ∧ q = p + t • x}

/-- Extreme normalized ray directions give genuine edges of the original
abstract polytope. No half-space presentation is needed. -/
theorem nativeForwardRaySection_edge (s : Finset E) (p x : E)
    (hp : p ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ q ∈ s, q ≠ p → 0 < f (q - p))
    (hx : x ∈ (nativeRadialSlice (convexHull ℝ (s : Set E)) p f).extremePoints ℝ) :
    let D := convexHull ℝ (s : Set E)
    let F := nativeForwardRaySection D p x
    Convex ℝ F ∧ IsExtreme ℝ D F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1 ∧ p ∈ F := by
  let D := convexHull ℝ (s : Set E)
  let F := nativeForwardRaySection D p x
  let H := f
  have hD : Convex ℝ D := convex_convexHull ℝ (s : Set E)
  have hx1 : H x = 1 := hx.1.2
  have h0 : H 0 = 0 := by simp [H]
  have hxne : x ≠ 0 := by intro e; rw [e, h0] at hx1; norm_num at hx1
  have hpF : p ∈ F := ⟨hp.1, 0, le_rfl, by simp⟩
  have hadd (u w) : H (u + w) = H u + H w := H.map_add u w
  have hsmul (u) (c : ℝ) : H (c • u) = c * H u := by rw [H.map_smul, smul_eq_mul]
  have hdir (u : E) (hu : u ∈ D) : u - p ∈ nativePolytopeTangentDirections D p := by
    exact ⟨1, one_pos, by simpa [add_comm p] using hu⟩
  refine ⟨?_, ⟨fun _ h ↦ h.1, ?_⟩, ?_, hpF⟩
  · intro u hu w hw a b ha hb hab
    obtain ⟨s, hs, he⟩ := hu.2
    obtain ⟨t, ht, he'⟩ := hw.2
    refine ⟨hD hu.1 hw.1 ha hb hab,
      a*s+b*t, add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht), ?_⟩
    rw [he, he', smul_add, smul_add, smul_smul, smul_smul, add_smul]
    have ep : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
    conv_rhs => rw [← ep]
    abel
  · intro u hu w hw q hq hseg
    obtain ⟨t, ht, hqt⟩ := hq.2
    by_cases ht0 : t = 0
    · have eq : q = p := by simp [hqt, ht0]
      rw [eq] at hseg
      rw [hp.2 hu hw hseg]
      exact hpF
    · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
      let U := u - p
      let W := w - p
      have hU := hdir u hu
      have hW := hdir w hw
      have he' : a • U + b • W = t • x := by
        change a • (u-p) + b • (w-p) = t • x
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, he, hqt]
        abel
      have hhe := congrArg H he'
      change H (a • U + b • W) = H (t • x) at hhe
      rw [hadd, hsmul, hsmul, hsmul, hx1, mul_one] at hhe
      by_cases hUz : U = 0
      · have eq : u = p := sub_eq_zero.mp hUz
        rwa [eq]
      · have hUp : 0 < H U := nativeVertex_height_pos_of_direction s p U hp.1 f hf hU hUz
        let X := (H U)⁻¹ • U
        have hX : X ∈ nativeRadialSlice D p H :=
          ⟨nativeRadialDirection_smul hp.1 hU _ (inv_nonneg.mpr hUp.le), by
            change H ((H U)⁻¹ • U) = 1
            rw [hsmul, inv_mul_cancel₀ hUp.ne']⟩
        have hUX : H U • X = U := by dsimp [X]; rw [smul_smul, mul_inv_cancel₀ hUp.ne', one_smul]
        have hxx : X = x := by
          by_cases hWz : W = 0
          · have e : a * H U = t := by rwa [hWz, h0, mul_zero, add_zero] at hhe
            rw [hWz, smul_zero, add_zero, ← hUX, smul_smul, e] at he'
            exact (smul_right_injective _ ht'.ne') he'
          · have hWp : 0 < H W := nativeVertex_height_pos_of_direction s p W hp.1 f hf hW hWz
            let Y := (H W)⁻¹ • W
            have hY : Y ∈ nativeRadialSlice D p H :=
              ⟨nativeRadialDirection_smul hp.1 hW _ (inv_nonneg.mpr hWp.le), by
                change H ((H W)⁻¹ • W) = 1
                rw [hsmul, inv_mul_cancel₀ hWp.ne']⟩
            have hWY : H W • Y = W := by dsimp [Y]; rw [smul_smul, mul_inv_cancel₀ hWp.ne', one_smul]
            apply hx.2 hX hY
            refine ⟨a * H U / t, b * H W / t, div_pos (mul_pos ha hUp) ht',
              div_pos (mul_pos hb hWp) ht', ?_, ?_⟩
            · rw [← add_div, hhe, div_self ht'.ne']
            · calc
                _ = t⁻¹ • (a • (H U • X) + b • (H W • Y)) := by
                  simp only [smul_add, smul_smul, div_eq_inv_mul]
                _ = x := by rw [hUX, hWY, he', smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
        refine ⟨hu, H U, hUp.le, ?_⟩
        rw [← hxx, hUX]
        simp [U]
  · have hspan : vectorSpan ℝ F = ℝ ∙ x := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hpF]
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨t, -, e⟩ := hq.2
        change q - p ∈ ℝ ∙ x
        rw [e, add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
      · obtain ⟨t, ht, htD⟩ :=
          hx.1.1
        apply Submodule.span_le.mpr
        intro y hy
        rw [mem_singleton_iff.mp hy]
        have hmem : (p + t • x) -ᵥ p ∈ Submodule.span ℝ ((· -ᵥ p) '' F) :=
          Submodule.subset_span ⟨_, ⟨htD, ⟨t, ht.le, rfl⟩⟩, rfl⟩
        rw [vsub_eq_sub, add_sub_cancel_left] at hmem
        simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
          Submodule.smul_mem (Submodule.span ℝ ((· -ᵥ p) '' F)) t⁻¹ hmem
    rw [hspan, finrank_span_singleton hxne]


end CannasHarness.Delzant
