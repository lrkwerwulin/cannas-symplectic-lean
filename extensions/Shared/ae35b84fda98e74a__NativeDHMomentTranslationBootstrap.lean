import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-! The exact bootstrap for the ambient normalized collar of Lemma 30.6:
the true trajectory remains in the normalization strip as long as the
predicted signed translation does, without assuming this in advance. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
noncomputable section
open Set
namespace NativeDHMomentTranslationBootstrap

/-- A continuous scalar curve of derivative one whenever its actual value
is in the open band is exactly translation on the predicted safe interval.
The conclusion does not assume that the curve is already in that interval
at the times under consideration. -/
theorem translates_of_deriv_one_in_band (f : ℝ → ℝ) (hf : Continuous f) (ρ : ℝ)
    (hDer : ∀ u, |f u| < ρ → HasDerivAt f 1 u)
    (t : ℝ) (ht : |f 0| + |t| < ρ) : f t = f 0+t := by
  let S : Set ℝ := {u | |f u| < ρ}
  let g : ℝ → ℝ := f - id
  let J : Set ℝ := Ioo (-(ρ-|f 0|)) (ρ-|f 0|)
  let W : Set ℝ := S ∩ g ⁻¹' {f 0}
  have h0 : |f 0| < ρ := (le_add_of_nonneg_right (abs_nonneg t)).trans_lt ht
  have hS : IsOpen S := isOpen_lt hf.abs continuous_const
  have hG : Continuous g := hf.sub continuous_id
  have hG' (u : ℝ) (hu : u ∈ S) : HasDerivAt g 0 u := by
    simpa only [sub_self] using (hDer u hu).sub (hasDerivAt_id u)
  have hGz : S.EqOn (fderiv ℝ g) 0 := by
    intro u hu
    rw [(hG' u hu).hasFDerivAt.fderiv]
    simp
  have hW : IsOpen W := hS.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun u hu ↦ (hG' u hu).differentiableAt.differentiableWithinAt) hGz {f 0}
  have hC : closure W ⊆ g ⁻¹' {f 0} :=
    closure_minimal inter_subset_right (isClosed_singleton.preimage hG)
  have hJ : IsPreconnected J := (convex_Ioo _ _).isPreconnected
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith only [h0],by linarith only [h0]⟩
  have h0W : (0 : ℝ) ∈ W := ⟨h0,by simp [g]⟩
  have hJW : J ⊆ W := hJ.subset_of_closure_inter_subset hW ⟨0,h0J,h0W⟩ (by
    intro u hu
    have he : f u - u = f 0 := hC hu.1
    have hEq := sub_eq_iff_eq_add.mp he
    have hj : |u| < ρ-|f 0| := abs_lt.mpr hu.2
    have hρ : |f 0|+|u| < ρ := by linarith only [hj]
    have huS : u ∈ S := by
      show |f u| < ρ
      rw [hEq]
      exact (abs_add_le _ _).trans_lt hρ
    exact ⟨huS,hC hu.1⟩)
  have htJ : t ∈ J := abs_lt.mp (by linarith only [ht] : |t| < ρ-|f 0|)
  exact sub_eq_iff_eq_add.mp (show f t-t = f 0 from (hJW htJ).2)

end NativeDHMomentTranslationBootstrap
