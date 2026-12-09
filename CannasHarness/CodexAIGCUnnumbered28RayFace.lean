import CannasHarness.CodexAIGCUnnumbered28ConeSlice
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false
noncomputable section

open Set

namespace CannasHarness.Delzant
variable {d n : ℕ}

private theorem ch28Halfspace_convex (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    Convex ℝ (halfspacePolytope v bounds) := by
  intro u hu w hw a b ha hb hab j
  change dualProjection v (a • u + b • w) j ≤ bounds j
  have E : dualProjection v (a • u + b • w) j =
      a * dualProjection v u j + b * dualProjection v w j := by
    simp only [dualProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [E]
  calc
    _ ≤ a * bounds j + b * bounds j :=
      add_le_add (mul_le_mul_of_nonneg_left (hu j) ha) (mul_le_mul_of_nonneg_left (hw j) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

/-- The intersection with the genuine forward ray at a vertex. -/
def ch28ForwardRayFace (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  halfspacePolytope v bounds ∩ {q | ∃ t : ℝ, 0 ≤ t ∧ q = p + t • x}

theorem ch28ForwardRayFace_isEdge (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p x : Fin n → ℝ) (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (hx : x ∈ (ch28ActiveHeightSlice v bounds p).extremePoints ℝ) :
    IsEdge (halfspacePolytope v bounds) (ch28ForwardRayFace v bounds p x) ∧
      p ∈ ch28ForwardRayFace v bounds p x := by
  let D := halfspacePolytope v bounds
  let F := ch28ForwardRayFace v bounds p x
  let H := ch28ActiveHeight v bounds p
  have hx1 : H x = 1 := hx.1.2
  have h0 : H 0 = 0 := by simpa using ch28ActiveHeight_smul v bounds p x 0
  have hxne : x ≠ 0 := by intro e; rw [e, h0] at hx1; norm_num at hx1
  have hpF : p ∈ F := ⟨hp.1, 0, le_rfl, by simp⟩
  have hadd (u w) : H (u + w) = H u + H w := ch28ActiveHeight_add v bounds p u w
  have hsmul (u) (c : ℝ) : H (c • u) = c * H u := ch28ActiveHeight_smul v bounds p u c
  have hdir (u : Fin n → ℝ) (hu : u ∈ D) : u - p ∈ ch28ActiveDirectionCone v bounds p := by
    apply ch28ActiveDirectionCone_of_step v bounds p (u-p) 1 one_pos
    simpa using hu
  refine ⟨⟨?_, ⟨fun _ h ↦ h.1, ?_⟩, ?_⟩, hpF⟩
  · intro u hu w hw a b ha hb hab
    obtain ⟨s, hs, he⟩ := hu.2
    obtain ⟨t, ht, he'⟩ := hw.2
    refine ⟨ch28Halfspace_convex v bounds hu.1 hw.1 ha hb hab,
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
      · have hUp : 0 < H U := ch28ActiveHeight_pos_of_mem v bounds p U hp hU hUz
        let X := (H U)⁻¹ • U
        have hX : X ∈ ch28ActiveHeightSlice v bounds p :=
          ⟨ch28ActiveDirectionCone_smul v bounds p U _ (inv_nonneg.mpr hUp.le) hU, by
            change H ((H U)⁻¹ • U) = 1
            rw [hsmul, inv_mul_cancel₀ hUp.ne']⟩
        have hUX : H U • X = U := by dsimp [X]; rw [smul_smul, mul_inv_cancel₀ hUp.ne', one_smul]
        have hxx : X = x := by
          by_cases hWz : W = 0
          · have e : a * H U = t := by rwa [hWz, h0, mul_zero, add_zero] at hhe
            rw [hWz, smul_zero, add_zero, ← hUX, smul_smul, e] at he'
            exact (smul_right_injective _ ht'.ne') he'
          · have hWp : 0 < H W := ch28ActiveHeight_pos_of_mem v bounds p W hp hW hWz
            let Y := (H W)⁻¹ • W
            have hY : Y ∈ ch28ActiveHeightSlice v bounds p :=
              ⟨ch28ActiveDirectionCone_smul v bounds p W _ (inv_nonneg.mpr hWp.le) hW, by
                change H ((H W)⁻¹ • W) = 1
                rw [hsmul, inv_mul_cancel₀ hWp.ne']⟩
            have hWY : H W • Y = W := by dsimp [Y]; rw [smul_smul, mul_inv_cancel₀ hWp.ne', one_smul]
            apply hx.2 hX hY
            refine ⟨a * H U / t, b * H W / t, div_pos (mul_pos ha hUp) ht',
              div_pos (mul_pos hb hWp) ht', ?_, ?_⟩
            · rw [← add_div, hhe, div_self ht'.ne']
            · calc
                _ = t⁻¹ • (a • (H U • X) + b • (H W • Y)) := by
                  simp only [smul_add, smul_smul, div_eq_inv_mul] <;> ring_nf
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
          (ch28ActiveDirectionCone_iff_exists_step v bounds p x hp.1).mp hx.1.1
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

#print axioms CannasHarness.Delzant.ch28ForwardRayFace_isEdge
