import CannasHarness.Chapter30ActualDHConnectedWindows
import CannasHarness.Chapter30ActualCircleClockDensityScale
import Mathlib.MeasureTheory.Group.Measure

/-! Recenter the actual original pushforward, not just the
polynomial variable. The same original measure is returned
by translating the centered measure and actual Lebesgue
restriction back, with the polynomial degree unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section
open Set MeasureTheory Function
open scoped Polynomial ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

def bookTranslatedPolynomial (P : ℝ[X]) (a : ℝ) : ℝ[X] :=
  P.comp (Polynomial.X-Polynomial.C a)

theorem book_translated_polynomial_eval (P : ℝ[X]) (a s : ℝ) :
    (bookTranslatedPolynomial P a).eval s=P.eval (s-a) := by
  simp [bookTranslatedPolynomial]

theorem book_translated_polynomial_degree (P : ℝ[X]) (a : ℝ) :
    (bookTranslatedPolynomial P a).natDegree≤P.natDegree := by
  have h : (Polynomial.X-Polynomial.C a).natDegree≤1 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le (by simp) (by simp)
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ h).trans (by simp))

theorem actual_book_DH_untranslate_window (ν : Measure ℝ) (a r : ℝ) (P : ℝ[X])
    (h : BookDHOnWindow (Measure.map (fun y : ℝ => y-a) ν) (Ioo (-r) r) P) :
    BookDHOnWindow ν (Ioo (a-r) (a+r)) (bookTranslatedPolynomial P a) := by
  let I := Ioo (-r) r
  let J := Ioo (a-r) (a+r)
  let f : ℝ→ℝ := fun t => t+a
  let g : ℝ→ℝ := fun y => y-a
  have hf : Measurable f := measurable_add_const a
  have hg : Measurable g := measurable_sub_const a
  have hI : f⁻¹' J=I := by
    ext t
    change t+a∈J ↔ t∈I
    change (a-r<t+a ∧ t+a<a+r) ↔ (-r<t ∧ t<r)
    constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hGI (s : ℝ) (hs : s∈J) : s-a∈I :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine ⟨fun s hs => ?_,?_⟩
  · rw [book_translated_polynomial_eval]
    exact h.1 (s-a) (hGI s hs)
  · let W : ℝ→ℝ≥0∞ := fun s => ENNReal.ofReal (P.eval (s-a))
    have hW : Measurable W := (ENNReal.continuous_ofReal.comp P.continuous).measurable.comp hg
    have hFW : (fun t => ENNReal.ofReal (P.eval t))=W∘f := by
      funext t
      simp [W,f]
    have hv : Measure.map f ((volume : Measure ℝ).restrict I)=(volume : Measure ℝ).restrict J := by
      rw [←hI,←Measure.restrict_map hf measurableSet_Ioo]
      exact congrArg (fun τ : Measure ℝ => τ.restrict J)
        (measurePreserving_add_right (volume : Measure ℝ) a).map_eq
    have hν : Measure.map f (Measure.map g ν)=ν := by
      rw [Measure.map_map hf hg,show f∘g=id from funext (fun t => by simp [f,g]),Measure.map_id]
    have he := congrArg (Measure.map f) h.2
    change Measure.map f ((Measure.map g ν).restrict I) =
      Measure.map f (((volume : Measure ℝ).restrict I).withDensity (fun t => ENNReal.ofReal (P.eval t))) at he
    rw [←hI,←Measure.restrict_map hf measurableSet_Ioo,hν,hI,hFW,
      actual_density_map_composed _ f hf W hW,hv] at he
    simpa only [book_translated_polynomial_eval,W,J] using he

/-- At every point of the same open connected chamber, suppose
the actual centered measure admits the already established
local free-band formula there. Those local results glue to one
genuine polynomial of the same degree bound for the original
unshifted measure on the entire chamber. -/
theorem actual_book_DH_connected_chamber_from_centered_local
    (ν : Measure ℝ) (U : Set ℝ) (hU : IsOpen U) (hCon : IsPreconnected U) (d : ℕ)
    (hLocal : ∀ a∈U, ∃ r : ℝ, 0<r ∧ ∃ P : ℝ[X], P.natDegree≤d ∧
      BookDHOnWindow (Measure.map (fun y : ℝ => y-a) ν) (Ioo (-r) r) P) :
    ∃ P : ℝ[X], P.natDegree≤d ∧ BookDHOnWindow ν U P := by
  refine actual_book_DH_one_polynomial_on_connected_open_region ν U hU hCon d ?_
  intro a ha
  obtain ⟨r,hr,P,hD,hP⟩ := hLocal a ha
  let J := Ioo (a-r) (a+r)
  let V := J∩U
  have hJ : IsOpen J := isOpen_Ioo
  have hV : IsOpen V := hJ.inter hU
  have hAV : a∈V := ⟨⟨by linarith,by linarith⟩,ha⟩
  let Q := bookTranslatedPolynomial P a
  have hQ := actual_book_DH_untranslate_window ν a r P hP
  exact ⟨V,hV,hAV,inter_subset_right,Q,(book_translated_polynomial_degree P a).trans hD,
    book_DH_on_window_restrict ν J V Q hV.measurableSet inter_subset_left hQ⟩

/-- Applied to a genuine moment pushforward, centering at a
regular level means replacing the original moment by μ-a.
The conclusion uses the identical original ambient measure. -/
theorem actual_book_DH_chamber_of_original_centered_moments {M : Type*} [MeasurableSpace M]
    (η : Measure M) (μ : M→ℝ) (hμ : Measurable μ)
    (U : Set ℝ) (hU : IsOpen U) (hCon : IsPreconnected U) (d : ℕ)
    (hLocal : ∀ a∈U, ∃ r : ℝ, 0<r ∧ ∃ P : ℝ[X], P.natDegree≤d ∧
      BookDHOnWindow (Measure.map (fun x => μ x-a) η) (Ioo (-r) r) P) :
    ∃ P : ℝ[X], P.natDegree≤d ∧ BookDHOnWindow (Measure.map μ η) U P := by
  refine actual_book_DH_connected_chamber_from_centered_local (Measure.map μ η) U hU hCon d ?_
  intro a ha
  obtain ⟨r,hr,P,hD,hP⟩ := hLocal a ha
  refine ⟨r,hr,P,hD,?_⟩
  rw [Measure.map_map (measurable_sub_const a) hμ]
  exact hP

#print axioms book_translated_polynomial_eval
#print axioms book_translated_polynomial_degree
#print axioms actual_book_DH_untranslate_window
#print axioms actual_book_DH_connected_chamber_from_centered_local
#print axioms actual_book_DH_chamber_of_original_centered_moments
end CannasHarness.Smooth.Ch30BookCircle
