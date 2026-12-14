import CannasHarness.Chapter16ActualLocalPluriharmonicDifference

/-! The actual coordinate operators of two smooth real functions on
the same true complex chart domain, with a holomorphic difference witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section
open Set
open scoped ContDiff
open CannasHarness.Ch16ActualPotential CannasHarness.Ch17KahlerSeparate

variable {n : ℕ}
local notation "V" => Fin n → ℂ

theorem raw_book_equal_local_potentials_and_holomorphic_real_difference
    {U : Set V} {a : V} {f g : V → ℝ}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    (∀ x ∈ U, ∀ u v : V,
      (Complex.I/2) *
       (kahlerDzPart (fderiv ℝ (potentialTrueDbarValue f v) x) u -
        kahlerDzPart (fderiv ℝ (potentialTrueDbarValue f u) x) v) =
      (potentialTrueRealTwoForm f x u v : ℂ)) ∧
    ((∀ x ∈ U, potentialTrueRealTwoForm f x = potentialTrueRealTwoForm g x) ↔
      ∃ F : V → ℂ, DifferentiableOn ℂ F U ∧ (∀ x ∈ U, (F x).re = f x-g x) ∧ (F a).im = 0) :=
  ⟨fun _ hx u v => potentialTruePartialDbar_normalization hU hf hx u v,
    potentialTrueSameForms_iff_holomorphic_difference hU hstar hf hg⟩

#print axioms raw_book_equal_local_potentials_and_holomorphic_real_difference
