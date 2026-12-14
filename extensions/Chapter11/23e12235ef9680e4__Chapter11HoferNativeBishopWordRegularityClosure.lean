import CannasHarness.Chapter11HoferNativeBishopOrderedJetWord

/-! Do not infer C∞ simply from pointwise jet values: every actual
ordered jet must be C¹ on a positive neighborhood. The genuine
two-axis reconstruction then builds finite-order regularity on
common windows and hence C∞ at their original center. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19100000
set_option synthInstance.maxHeartbeats 1110000
noncomputable section
open Set Filter Metric Function Topology
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_two_axes_reconstruct_true_operator_regularity
    (f : P→F) {U : Set P} {k : ℕ∞ω}
    (hS : ContDiffOn ℝ k (nativeBishopCRJet f domainS) U)
    (hT : ContDiffOn ℝ k (nativeBishopCRJet f domainT) U) :
    ContDiffOn ℝ k (fderiv ℝ f) U := by
  let Cₛ := ContinuousLinearMap.smulRightL ℝ P F (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Cₜ := ContinuousLinearMap.smulRightL ℝ P F (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hRec : (fun z=>Cₛ (nativeBishopCRJet f domainS z)+Cₜ (nativeBishopCRJet f domainT z))=
      fderiv ℝ f := by
    funext z
    apply ContinuousLinearMap.ext
    intro y
    have hy : y.1 • domainS+y.2 • domainT=y := by ext <;> simp [domainS,domainT]
    change y.1 • fderiv ℝ f z domainS+y.2 • fderiv ℝ f z domainT=fderiv ℝ f z y
    rw [←map_smul,←map_smul,←map_add,hy]
  rw [←hRec]
  exact (Cₛ.contDiff.comp_contDiffOn hS).add (Cₜ.contDiff.comp_contDiffOn hT)

theorem native_bishop_CR_all_words_C1_near_center_imply_true_smooth_at
    (f : P→F) (p : P)
    (hC₁ : ∀ w : NativeBishopCRWord,∃ r : ℝ,0<r ∧
      ContDiffOn ℝ 1 (nativeBishopCRWordJet f w) (ball p r)) :
    ContDiffAt ℝ ∞ f p := by
  have hN (n : ℕ) : ∀ w : NativeBishopCRWord, ∃ r : ℝ,0<r ∧
      ContDiffOn ℝ (n:ℕ∞ω) (nativeBishopCRWordJet f w) (ball p r) := by
    induction n with
    | zero =>
      intro w
      obtain ⟨r,hr,h⟩ := hC₁ w
      exact ⟨r,hr,h.of_le (by simp)⟩
    | succ n hn =>
      intro w
      let q := nativeBishopCRWordJet f w
      obtain ⟨r₀,hr₀,hq⟩ := hC₁ w
      obtain ⟨r₁,hr₁,hS⟩ := hn (0::w)
      obtain ⟨r₂,hr₂,hT⟩ := hn (1::w)
      let r := min r₀ (min r₁ r₂)
      have hr : 0<r := lt_min hr₀ (lt_min hr₁ hr₂)
      have h₀ : r≤r₀ := min_le_left _ _
      have h₁ : r≤r₁ := (min_le_right _ _).trans (min_le_left _ _)
      have h₂ : r≤r₂ := (min_le_right _ _).trans (min_le_right _ _)
      have hDs : ContDiffOn ℝ (n:ℕ∞ω) (nativeBishopCRJet q domainS) (ball p r) := by
        simpa only [nativeBishopCRWordJet,native_bishop_CR_word_direction_zero] using
          hS.mono (ball_subset_ball h₁)
      have hDt : ContDiffOn ℝ (n:ℕ∞ω) (nativeBishopCRJet q domainT) (ball p r) := by
        simpa only [nativeBishopCRWordJet,native_bishop_CR_word_direction_one] using
          hT.mono (ball_subset_ball h₂)
      refine ⟨r,hr,?_⟩
      rw [Nat.cast_succ]
      exact (contDiffOn_succ_iff_fderiv_of_isOpen (n:=(n:ℕ∞ω)) isOpen_ball).mpr
        ⟨(hq.differentiableOn one_ne_zero).mono (ball_subset_ball h₀),by simp,
          native_bishop_CR_two_axes_reconstruct_true_operator_regularity q hDs hDt⟩
  apply contDiffAt_infty.mpr
  intro n
  obtain ⟨r,hr,h⟩ := hN n []
  exact h.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))

#print axioms native_bishop_CR_two_axes_reconstruct_true_operator_regularity
#print axioms native_bishop_CR_all_words_C1_near_center_imply_true_smooth_at
end CannasHarness.Smooth.Ch11HoferNativeBubble
