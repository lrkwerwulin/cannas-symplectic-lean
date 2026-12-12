import CannasHarness.Chapter30ActualDHTranslateClock

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Polynomial ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawChamber

/-- On a real interval overlap the two entire polynomials,
not just their density values or derivative at the center,
are forced equal by equality of the original Borel measure. -/
theorem raw_overlap_without_polynomial_witness (ν : Measure ℝ) (P Q : ℝ[X])
    (hp : BookDHOnWindow ν (Ioo (-1) 1) P) (hq : BookDHOnWindow ν (Ioo 0 2) Q) : P=Q := by
  have h : (Ioo (-1:ℝ) 1∩Ioo 0 2).Nonempty := ⟨(1:ℝ)/2,by norm_num⟩
  exact actual_book_DH_polynomials_agree_on_overlap ν _ _ P Q isOpen_Ioo isOpen_Ioo h hp hq

theorem raw_one_poly_on_open_interval_uses_original_pushforward
    {M : Type*} [MeasurableSpace M] (η : Measure M) (μ : M→ℝ) (hμ : Measurable μ)
    (a b : ℝ) (d : ℕ)
    (hLocal : ∀ x∈Ioo a b, ∃ r : ℝ, 0<r ∧ ∃ P : ℝ[X], P.natDegree≤d ∧
      BookDHOnWindow (Measure.map (fun m => μ m-x) η) (Ioo (-r) r) P) :
    ∃ P : ℝ[X], P.natDegree≤d ∧
      (∀ s∈Ioo a b,0≤P.eval s) ∧ (Measure.map μ η).restrict (Ioo a b)=
        ((volume:Measure ℝ).restrict (Ioo a b)).withDensity (fun s => ENNReal.ofReal (P.eval s)) :=
  actual_book_DH_chamber_of_original_centered_moments η μ hμ _ isOpen_Ioo isPreconnected_Ioo d hLocal

#print axioms raw_overlap_without_polynomial_witness
#print axioms raw_one_poly_on_open_interval_uses_original_pushforward
end CannasHarness.Smooth.Ch30BookCircle.RawChamber
