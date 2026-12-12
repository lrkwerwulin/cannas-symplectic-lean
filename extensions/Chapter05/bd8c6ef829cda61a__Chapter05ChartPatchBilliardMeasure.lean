import CannasHarness.Chapter05QuotientChartMeasure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ChartPatchBilliardMeasure
open Ch05QuotientChartMeasure Ch05CanonicalAnnulusArea Ch05NativeArclengthCharts
open Ch05PhaseProductHomeomorph Ch05NativeQuotientAnnulus
open Ch05OriginalChiCircle Ch05OriginalChiAnnulus Ch05AllValidChartReturn Ch05ActualLocalAreaMeasure

/-- Actual inverse-chart measure equality on its true target. -/
theorem arclengthChart_inverse_measure (c : ℝ) (s : Set QuotientAnnulus)
    (hs : MeasurableSet s) (hsub : s ⊆ (arclengthChart c).target) :
    volume ((arclengthChart c).symm '' s) = annulusArea s := by
  have hss : (arclengthChart c).symm '' s ⊆ (arclengthChart c).source := by
    rintro x ⟨z, hz, rfl⟩
    exact (arclengthChart c).map_target (hsub hz)
  have he : arclengthChart c '' ((arclengthChart c).symm '' s) = s := by
    ext z
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [(arclengthChart c).right_inv (hsub hy)] using hy
    · intro hz
      exact ⟨(arclengthChart c).symm z, ⟨z, hz, rfl⟩, (arclengthChart c).right_inv (hsub hz)⟩
  have hm := arclengthChart_measure_image c ((arclengthChart c).symm '' s)
    (partial_image_measurable (arclengthChart c).symm s hs hsub) hss
  rw [he] at hm
  exact hm.symm

/-- The original quotient chart target removes precisely its angular cut,
with NO omitted tangential interval points. -/
theorem arclengthChart_target_iff (c : ℝ) (z : QuotientAnnulus) :
    z ∈ (arclengthChart c).target ↔ z.1 ≠ (c : AddCircle (1 : ℝ)) := by
  simp [arclengthChart, tangentialChart]

/-- Two ACTUAL cuts, 0 and 1/2, cover the entire native open annulus. -/
theorem two_arclength_targets_cover (z : QuotientAnnulus) :
    z ∈ (arclengthChart 0).target ∨ z ∈ (arclengthChart (1 / 2)).target := by
  have hhalf : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ (0 : ℝ) := by
    have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).map_source
      (x := (1 / 2 : ℝ)) (by norm_num)
    exact h
  rw [arclengthChart_target_iff, arclengthChart_target_iff]
  by_cases hz : z.1 = ((0 : ℝ) : AddCircle (1 : ℝ))
  · right
    intro h
    exact hhalf (h.symm.trans hz)
  · exact Or.inl hz

/-- Actual standard-area preservation on every measurable quotient patch
whose input and output lie in prescribed true quotient charts. Local
Jacobian ONE and both chart-measure identifications are proved suppliers,
not extra hypotheses. -/
theorem actual_billiard_patch_measure
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (B : Set QuotientAnnulus)
    (hB : MeasurableSet B)
    (hin : B ⊆ (arclengthChart ci).target)
    (hout : B ⊆ (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId) ⁻¹' (arclengthChart co).target) :
    annulusArea ((chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId) '' B) = annulusArea B := by
  let A := chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
  let e := actualPartialReturn K hK hs χ hχ hb hu hp hId ci co
  let S := (arclengthChart ci).symm '' B
  have hS : MeasurableSet S := partial_image_measurable (arclengthChart ci).symm B hB hin
  have hsub : S ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    apply (actualPartialReturn_source_iff K hK hs χ hχ hb hu hp hId ci co _).mpr
    refine ⟨(arclengthChart ci).map_target (hin hz), ?_⟩
    rw [(arclengthChart ci).right_inv (hin hz)]
    exact hout hz
  have hES : MeasurableSet (e '' S) := partial_image_measurable e S hS hsub
  have hESsub : e '' S ⊆ (arclengthChart co).source := by
    rintro y ⟨x, hx, rfl⟩
    have hh := (actualPartialReturn_source_iff K hK hs χ hχ hb hu hp hId ci co x).mp (hsub hx)
    exact (arclengthChart co).map_target hh.2
  have heq : arclengthChart co '' (e '' S) = A '' B := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      change A z = arclengthChart co ((arclengthChart co).symm (A (arclengthChart ci ((arclengthChart ci).symm z))))
      rw [(arclengthChart ci).right_inv (hin hz), (arclengthChart co).right_inv (hout hz)]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e ((arclengthChart ci).symm z), ⟨(arclengthChart ci).symm z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
      change arclengthChart co ((arclengthChart co).symm (A (arclengthChart ci ((arclengthChart ci).symm z)))) = A z
      rw [(arclengthChart ci).right_inv (hin hz), (arclengthChart co).right_inv (hout hz)]
  calc
    annulusArea (A '' B) = annulusArea (arclengthChart co '' (e '' S)) := congrArg annulusArea heq.symm
    _ = volume (e '' S) := arclengthChart_measure_image co (e '' S) hES hESsub
    _ = volume S := actual_chart_return_volume_image K hK hs χ hχ hb hu hp hId ci co S hS hsub
    _ = annulusArea B := arclengthChart_inverse_measure ci B hB hin

#print axioms arclengthChart_inverse_measure
#print axioms arclengthChart_target_iff
#print axioms two_arclength_targets_cover
#print axioms actual_billiard_patch_measure
end CannasHarness.Smooth.Ch05ChartPatchBilliardMeasure
