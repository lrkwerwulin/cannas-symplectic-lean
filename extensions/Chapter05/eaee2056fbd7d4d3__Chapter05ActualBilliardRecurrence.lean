import CannasHarness.Chapter05GlobalBilliardMeasure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ActualBilliardRecurrence
open Ch05GlobalBilliardMeasure Ch05CanonicalAnnulusArea
open Ch05PhaseProductHomeomorph Ch05NativeQuotientAnnulus Ch05OriginalChiCircle Ch05OriginalChiAnnulus
open Ch05InwardChordHomeomorph Ch05ContinuousSpecularReturn

/-- Actual billiards return some point of EVERY positive-measure set after
a strictly positive number of genuine collisions. This uses the actual
proved standard quotient area, not an abstract supplied invariant measure. -/
theorem actual_billiard_positive_set_return
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (B : Set QuotientAnnulus)
    (hB : NullMeasurableSet B annulusArea) (hpos : annulusArea B ≠ 0) :
    ∃ q ∈ B, ∃ N : ℕ, 0 < N ∧
      (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId)^[N] q ∈ B := by
  letI := annulusArea_finite
  obtain ⟨q, hq, N, hN, hr⟩ :=
    (actual_billiard_measurePreserving K hK hs χ hχ hb hu hp hId).exists_mem_iterate_mem hB hpos
  exact ⟨q, hq, N, Nat.pos_of_ne_zero hN, hr⟩

/-- EXACT original §5.3, p41:b002 billiard application: in EVERY
neighborhood of EVERY phase point there is a phase q that returns to the
same neighborhood after a positive number of ACTUAL billiard collisions.
It does NOT say that the given center p itself is recurrent or periodic. -/
theorem actual_billiard_eternal_return
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (p : QuotientAnnulus) (V : Set QuotientAnnulus)
    (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, ∃ N : ℕ, 0 < N ∧
      (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId)^[N] q ∈ V := by
  letI := annulusArea_openPos
  obtain ⟨U, hUV, hU, hpU⟩ := mem_nhds_iff.mp hV
  obtain ⟨q, hq, N, hN, hr⟩ := actual_billiard_positive_set_return K hK hs χ hχ hb hu hp hId U
    hU.measurableSet.nullMeasurableSet (hU.measure_ne_zero annulusArea ⟨p, hpU⟩)
  exact ⟨q, hUV hq, N, hN, hUV hr⟩

/-- A genuine consequence with arbitrarily large return time. The
returning q may depend on the bound L; no almost-everywhere recurrence
claim is smuggled in by changing that quantifier order. -/
theorem actual_billiard_arbitrarily_late_return
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (p : QuotientAnnulus) (V : Set QuotientAnnulus)
    (hV : V ∈ 𝓝 p) (L : ℕ) :
    ∃ q ∈ V, ∃ N : ℕ, L < N ∧
      (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId)^[N] q ∈ V := by
  letI := annulusArea_openPos
  letI := annulusArea_finite
  obtain ⟨U, hUV, hU, hpU⟩ := mem_nhds_iff.mp hV
  have hmp := (actual_billiard_measurePreserving K hK hs χ hχ hb hu hp hId).iterate (L + 1)
  obtain ⟨q, hq, m, hm, hr⟩ := hmp.exists_mem_iterate_mem hU.measurableSet.nullMeasurableSet
    (hU.measure_ne_zero annulusArea ⟨p, hpU⟩)
  refine ⟨q, hUV hq, (L + 1) * m, ?_, ?_⟩
  · have hmpos := Nat.pos_of_ne_zero hm
    nlinarith
  · apply hUV
    simpa only [Function.iterate_mul] using hr

/-- Genuine original physical phase and original quotient coordinates
intertwine EVERY iterate of the constructed first-flight-plus-reflection
return. -/
theorem actual_physical_iteration_conjugacy
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (N : ℕ) (s : InwardPhase K) :
    chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId
      ((billiardReturnHomeomorph K hK hs χ hχ hb hu hp)^[N] s) =
    (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId)^[N]
      (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId s) := by
  let H := chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId
  let R := billiardReturnHomeomorph K hK hs χ hχ hb hu hp
  let A := chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
  have hc : Function.Semiconj H R A := by
    intro x
    change H (R x) = H (R (H.symm (H x)))
    rw [H.symm_apply_apply]
  exact hc.iterate_right N s

/-- The original eternal-return application on the TRUE physical inward
unit-velocity phase, with its inherited native topology. No recurrence
or invariant-measure premise is input. -/
theorem actual_physical_billiard_eternal_return
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (p : InwardPhase K) (V : Set (InwardPhase K))
    (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, ∃ N : ℕ, 0 < N ∧
      (billiardReturnHomeomorph K hK hs χ hχ hb hu hp)^[N] q ∈ V := by
  let H := chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId
  have hW : H.symm ⁻¹' V ∈ 𝓝 (H p) := H.symm.continuous.continuousAt.preimage_mem_nhds
    (by simpa only [H.symm_apply_apply] using hV)
  obtain ⟨q, hq, N, hN, hr⟩ := actual_billiard_eternal_return K hK hs χ hχ hb hu hp hId (H p) (H.symm ⁻¹' V) hW
  refine ⟨H.symm q, hq, N, hN, ?_⟩
  have hi := congrArg H.symm (actual_physical_iteration_conjugacy K hK hs χ hχ hb hu hp hId N (H.symm q))
  change H.symm (H ((billiardReturnHomeomorph K hK hs χ hχ hb hu hp)^[N] (H.symm q))) =
    H.symm ((chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId)^[N] (H (H.symm q))) at hi
  rw [H.symm_apply_apply, H.apply_symm_apply] at hi
  rw [hi]
  exact hr

#print axioms actual_billiard_positive_set_return
#print axioms actual_billiard_eternal_return
#print axioms actual_billiard_arbitrarily_late_return
#print axioms actual_physical_iteration_conjugacy
#print axioms actual_physical_billiard_eternal_return
end CannasHarness.Smooth.Ch05ActualBilliardRecurrence
