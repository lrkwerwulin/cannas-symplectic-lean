import CannasHarness.CodexAIGCChapter29NativeHirzebruchLevel

/-! Actual freeness of the weighted two-circle action on the whole
Hirzebruch level, including all vanishing-coordinate strata. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace CannasHarness.Delzant.Ch29Hirzebruch

private theorem hirz_pair_coord_ne_zero (v : HirzPair) (h : 0 < hirzEnergy v) :
    v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra h'
  have h₀ : v 0 = 0 := Classical.byContradiction (fun h₀ ↦ h' (Or.inl h₀))
  have h₁ : v 1 = 0 := Classical.byContradiction (fun h₁ ↦ h' (Or.inr h₁))
  have he : hirzEnergy v = 0 := by
    unfold hirzEnergy
    rw [h₀,h₁,Complex.normSq_zero,add_zero]
  exact (ne_of_gt h) he

private theorem circle_eq_one_of_mul_eq {g : Circle} {v : ℂ} (hv : v ≠ 0)
    (h : (g : ℂ)*v = v) : g = 1 := by
  have he : (g:ℂ)*v = ((1:Circle):ℂ)*v := h.trans (one_mul v).symm
  exact Circle.ext (mul_right_cancel₀ hv he)

/-- Freeness holds on every face of the true level. The nonzero
second pair first forces the base phase to one, and the unit first
pair then forces the fiber phase to one. -/
theorem hirzLevelAction_free (n : ℕ) (z : HirzLevel n) (g : HirzTorus)
    (h : hirzScale n g z.val = z.val) : g = 1 := by
  have h₂ : g.2 = 1 := by
    obtain h₀ | h₁ := hirz_pair_coord_ne_zero z.val.2 (hirzLevel_energy₂_pos n z)
    · exact circle_eq_one_of_mul_eq h₀ (congrArg (fun x : HirzAmbient ↦ x.2 0) h)
    · exact circle_eq_one_of_mul_eq h₁ (congrArg (fun x : HirzAmbient ↦ x.2 1) h)
  have hpos : 0 < hirzEnergy z.val.1 := by rw [hirzLevel_energy₁ n z]; norm_num
  have h₁ : g.1 = 1 := by
    obtain h₀ | h₁ := hirz_pair_coord_ne_zero z.val.1 hpos
    · have he : (((g.1 * g.2^n : Circle) : ℂ))*z.val.1 0 = z.val.1 0 :=
        congrArg (fun x : HirzAmbient ↦ x.1 0) h
      rw [h₂,one_pow,mul_one] at he
      exact circle_eq_one_of_mul_eq h₀ he
    · exact circle_eq_one_of_mul_eq h₁ (congrArg (fun x : HirzAmbient ↦ x.1 1) h)
  exact Prod.ext h₁ h₂

end CannasHarness.Delzant.Ch29Hirzebruch
