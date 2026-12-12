import CannasHarness.Chapter05NativeArclengthCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ArclengthReturnSmoothCharts
open Ch05NativeArclengthCharts Ch05OriginalChiSmoothFamily Ch05SmoothNativeMirrorReturn
open Ch05OriginalChiAnnulus Ch05OriginalChiCircle Ch05OriginalChiOrientation
open Ch05InwardChordHomeomorph Ch05ContinuousSpecularReturn Ch05NativeQuotientAnnulus

/-- Actual conjugation by the literal original chi phase coordinates. -/
def chiPhaseConjugate (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (T : InwardPhase K ≃ₜ InwardPhase K) :
    QuotientAnnulus ≃ₜ QuotientAnnulus :=
  (((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm).trans T).trans
    (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId)

/-- Genuine local chart representation, using native OPEN quotient
charts with explicit valid source and target at the base point. A real
output lift is CONSTRUCTED from the full-frontier inverse, not supplied. -/
theorem native_arclength_chart_smooth_of_physical
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (T : InwardPhase K ≃ₜ InwardPhase K)
    (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1)
    (hphys : ContDiffAt ℝ ∞ (fun y => (T (originalInputPhase K hK hs χ hχ hb hu hp y)).1) z) :
    ∃ a : ℝ,
      χ a = (T (originalInputPhase K hK hs χ hχ hb hu hp z)).1.1 ∧
      z ∈ (arclengthChart (z.1 - 1 / 2)).source ∧
      chiPhaseConjugate K hK hs χ hχ hb hu hp hId T (arclengthChart (z.1 - 1 / 2) z) ∈
        (arclengthChart (a - 1 / 2)).target ∧
      ContDiffAt ℝ ∞ (fun y => (arclengthChart (a - 1 / 2)).symm
        (chiPhaseConjugate K hK hs χ hχ hb hu hp hId T (arclengthChart (z.1 - 1 / 2) y))) z := by
  let H := chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId
  let q : ℝ × ℝ → InwardPhase K := fun y => T (originalInputPhase K hK hs χ hχ hb hu hp y)
  have hpos : ContDiffAt ℝ ∞ (fun y => (q y).1.1) z :=
    ContDiffAt.comp (f := fun y => (q y).1) (g := Prod.fst) z contDiffAt_fst hphys
  have hvel : ContDiffAt ℝ ∞ (fun y => (q y).1.2) z :=
    ContDiffAt.comp (f := fun y => (q y).1) (g := Prod.snd) z contDiffAt_snd hphys
  obtain ⟨a, ha⟩ : ∃ a, χ a = (q z).1.1 := by rw [← mem_range, hb]; exact (q z).2.1
  obtain ⟨W, hW, hWa, ψ, hψ, hψa, hrec⟩ :=
    exists_actual_frontier_parameter_recovery K χ hχ hu hb hp hId a
  have hWz : (q z).1.1 ∈ W := ha ▸ hWa
  let A : ℝ × ℝ → ℝ := fun y => ψ (q y).1.1
  let B : ℝ × ℝ → ℝ := fun y => inner ℝ (q y).1.2 (deriv χ (A y))
  let g : ℝ × ℝ → ℝ × ℝ := fun y => (A y, B y)
  have hA : ContDiffAt ℝ ∞ A z := (hψ.contDiffAt (hW.mem_nhds hWz)).comp z hpos
  have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hB : ContDiffAt ℝ ∞ B z := hvel.inner ℝ (hd.contDiffAt.comp z hA)
  have hg : ContDiffAt ℝ ∞ g z := hA.prodMk hB
  have hAz : A z = a := by change ψ (q z).1.1 = a; rw [← ha]; exact hψa
  have haout : A z ∈ Ioo (a - 1 / 2) (a - 1 / 2 + 1) := by rw [hAz]; constructor <;> linarith
  have hstay : ∀ᶠ y in 𝓝 z, (q y).1.1 ∈ W := hpos.continuousAt (hW.mem_nhds hWz)
  have hinput : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.2 ∈ Ioo (-1 : ℝ) 1 :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hz)
  have hout : ∀ᶠ y in 𝓝 z, A y ∈ Ioo (a - 1 / 2) (a - 1 / 2 + 1) :=
    hA.continuousAt (isOpen_Ioo.mem_nhds haout)
  have hlocal : ∀ᶠ y in 𝓝 z,
      (arclengthChart (a - 1 / 2)).symm
        (chiPhaseConjugate K hK hs χ hχ hb hu hp hId T (arclengthChart (z.1 - 1 / 2) y)) = g y ∧
      chiPhaseConjugate K hK hs χ hχ hb hu hp hId T (arclengthChart (z.1 - 1 / 2) y) ∈
        (arclengthChart (a - 1 / 2)).target := by
    filter_upwards [hstay, hinput, hout] with y hy hα hyout
    have hparam : χ (A y) = (q y).1.1 := hrec _ hy (q y).2.1
    have hfwd := chiAnnulus_forward_at_parameter K hK hs χ hχ hb hu hp hId (q y) (A y) hparam
    have hβ : B y ∈ Ioo (-1 : ℝ) 1 := by
      have hmem := (H (q y)).2.2
      rw [hfwd.2] at hmem
      exact hmem
    have hin : H.symm (arclengthChart (z.1 - 1 / 2) y) =
        originalInputPhase K hK hs χ hχ hb hu hp y := by
      rw [arclengthChart_apply _ y hα]
      exact (originalInputPhase_eq_chi_inverse K hK hs χ hχ hb hu hp hId y hα).symm
    have he : chiPhaseConjugate K hK hs χ hχ hb hu hp hId T (arclengthChart (z.1 - 1 / 2) y) =
        arclengthChart (a - 1 / 2) (g y) := by
      change H (T (H.symm (arclengthChart (z.1 - 1 / 2) y))) = _
      rw [hin, arclengthChart_apply _ (g y) hβ]
      apply Prod.ext
      · exact hfwd.1
      · exact Subtype.ext hfwd.2
    have hsrc : g y ∈ (arclengthChart (a - 1 / 2)).source := by
      rw [arclengthChart_source]; exact ⟨hyout, hβ⟩
    constructor
    · rw [he]; exact (arclengthChart (a - 1 / 2)).left_inv hsrc
    · rw [he]; exact (arclengthChart (a - 1 / 2)).map_source hsrc
  refine ⟨a, ha, arclengthChart_center_source z hz, hlocal.self_of_nhds.2, ?_⟩
  exact hg.congr_of_eventuallyEq (hlocal.mono fun _ h => h.1)

/-- The true reflected billiard return is C-infinity in valid native
original arclength quotient charts at EVERY original input. -/
theorem actual_chi_return_smooth_in_native_charts
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, z ∈ (arclengthChart (z.1 - 1 / 2)).source ∧
      chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart (z.1 - 1 / 2) z) ∈
        (arclengthChart (a - 1 / 2)).target ∧
      ContDiffAt ℝ ∞ (fun y => (arclengthChart (a - 1 / 2)).symm
        (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId (arclengthChart (z.1 - 1 / 2) y))) z := by
  obtain ⟨a, _, hsrc, htgt, hsm⟩ := native_arclength_chart_smooth_of_physical K hK hs χ hχ hb hu hp hId
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp) z hz
    (original_chi_both_physical_returns_smooth K hK hs χ hχ hb hu hp hId z hz).1
  exact ⟨a, hsrc, htgt, hsm⟩

/-- The INVERSE literal return is independently C-infinity in valid
native arclength quotient charts. Smoothness is NOT inferred merely
from a smooth bijection or its topological inverse. -/
theorem actual_chi_inverse_return_smooth_in_native_charts
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ a : ℝ, z ∈ (arclengthChart (z.1 - 1 / 2)).source ∧
      (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId).symm (arclengthChart (z.1 - 1 / 2) z) ∈
        (arclengthChart (a - 1 / 2)).target ∧
      ContDiffAt ℝ ∞ (fun y => (arclengthChart (a - 1 / 2)).symm
        ((chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId).symm (arclengthChart (z.1 - 1 / 2) y))) z := by
  obtain ⟨a, _, hsrc, htgt, hsm⟩ := native_arclength_chart_smooth_of_physical K hK hs χ hχ hb hu hp hId
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp).symm z hz
    (original_chi_both_physical_returns_smooth K hK hs χ hχ hb hu hp hId z hz).2
  exact ⟨a, hsrc, htgt, hsm⟩

#print axioms native_arclength_chart_smooth_of_physical
#print axioms actual_chi_return_smooth_in_native_charts
#print axioms actual_chi_inverse_return_smooth_in_native_charts
end CannasHarness.Smooth.Ch05ArclengthReturnSmoothCharts
