import CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
import CannasHarness.Chapter29LiteralBookSphereNativePhase
import CannasHarness.Chapter29LiteralBookSphereScalarInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section

open Filter Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereScalarInverse
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio

theorem bookComplexNormSq_contDiff : ContDiff ℝ ∞ Complex.normSq := by
  have he : (fun z : ℂ => z.re*z.re+z.im*z.im) = Complex.normSq :=
    funext fun z => (Complex.normSq_apply z).symm
  rw [← he]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem bookComplexNorm_contDiffAt (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : ℂ => ‖a‖) z := by
  have hp : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hh := (literal_positive_sqrt_contDiffAt (Complex.normSq z) hp).comp z
    bookComplexNormSq_contDiff.contDiffAt
  change ContDiffAt ℝ ∞ (fun a : ℂ => Real.sqrt (Complex.normSq a)) z at hh
  have he : (fun a : ℂ => Real.sqrt (Complex.normSq a)) = fun a => ‖a‖ := funext fun a => by
    rw [Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg a)]
  rwa [he] at hh

theorem bookUnitizeValue_contDiffAt (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ bookUnitizeValue z := by
  have hN : ContDiffAt ℝ ∞ (fun u : ℂ => (‖u‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (bookComplexNorm_contDiffAt z hz)
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hv : ContDiffAt ℝ ∞ (fun u : ℂ => u / (‖u‖ : ℂ)) z := by
    have h : (fun u : ℂ => u / (‖u‖ : ℂ)) = fun u => u * (‖u‖ : ℂ)⁻¹ :=
      funext fun u => div_eq_mul_inv u (‖u‖ : ℂ)
    rw [h]
    exact contDiff_id.contDiffAt.mul (hN.inv hn)
  apply hv.congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ)))).mem_nhds hz] with y hy
  exact bookUnitizeValue_of_ne hy

/-- This is the actual clock coordinate on a nonzero original ambient
slot, with smoothness only on the genuine branch. -/
theorem bookAmbientClock_contDiffAt (k : Bool) (z : ℂ) (hz : z ≠ 0)
    (hs : bookUnitize z ∈ (bookPhaseClockChart k).source) :
    ContDiffAt ℝ ∞ (fun a : ℂ => bookPhaseClockChart k (bookUnitize a)) z := by
  let e := bookPhaseClockChart k
  let g := fun a : ℂ => e (bookUnitize a)
  let c := phaseChartSign k * (P (g z) * bookSpherePeriodRate)
  have hk : phaseChartSign k ≠ 0 := by cases k <;> norm_num [phaseChartSign]
  have hc : c ≠ 0 :=
    mul_ne_zero hk (mul_ne_zero (phaseClock_ne_zero (g z)) Complex.two_pi_I_ne_zero)
  obtain ⟨L,hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L c ≠ 0 := by
    by_cases hr : c.re = 0
    · refine ⟨Complex.imCLM,?_⟩
      intro hi
      exact hc (Complex.ext hr hi)
    · exact ⟨Complex.reCLM,hr⟩
  let f := fun t : ℝ => L (phaseChartParameter k t).val
  let h := fun a : ℂ => L (bookUnitizeValue a)
  have hf : ContDiffAt ℝ ∞ f (g z) :=
    (L.contDiff.comp (phaseChartParameter_contDiff k)).contDiffAt
  have hd : HasDerivAt f (L c) (g z) :=
    (L.hasFDerivAt (x := (phaseChartParameter k (g z)).val)).comp_hasDerivAt (g z)
      (show HasDerivAt (fun t : ℝ => (phaseChartParameter k t).val) c (g z) from
        (bookSpherePoleCharacter_hasDerivAt false (g z)).const_mul (phaseChartSign k))
  have hg : ContinuousAt g z :=
    (e.continuousAt hs).comp (bookUnitize_continuousAt hz)
  have hh : ContDiffAt ℝ ∞ h z :=
    L.contDiff.contDiffAt.comp z (bookUnitizeValue_contDiffAt z hz)
  have ha : ∀ᶠ y in 𝓝 z, bookUnitize y ∈ e.source :=
    (bookUnitize_continuousAt hz).eventually (e.open_source.mem_nhds hs)
  have he : (fun y => f (g y)) =ᶠ[𝓝 z] h := by
    filter_upwards [ha] with y hy
    change L ((e.symm (e (bookUnitize y))).val) = L (bookUnitize y).val
    rw [e.left_inv hy]
  exact (contMDiffAt_scalar_readout hf hd hL hg hh.contMDiffAt he).contDiffAt

theorem bookLevelRatio_contDiffAt (b : Bool) (w : C2) (hw : w (bookLevelBase b) ≠ 0) :
    ContDiffAt ℝ ∞ (bookLevelRatio b) w := by
  have h₀ : ContDiffAt ℝ ∞ (fun v : C2 => v (bookLevelBase b)) w :=
    (bookAuthorSlot (bookLevelBase b)).contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun v : C2 => v (bookLevelOther b)) w :=
    (bookAuthorSlot (bookLevelOther b)).contDiff.contDiffAt
  have h : bookLevelRatio b = fun u : C2 => u (bookLevelOther b) * (u (bookLevelBase b))⁻¹ :=
    funext fun u => div_eq_mul_inv (u (bookLevelOther b)) (u (bookLevelBase b))
  rw [h]
  exact h₁.mul (h₀.inv hw)

theorem bookLevelSectionRadius_contDiff : ContDiff ℝ ∞ bookSphereAuthorSectionRadius := by
  have hD : ContDiff ℝ ∞ bookRoundSphereDenominator :=
    contDiff_const.add bookComplexNormSq_contDiff
  have hR : ContDiff ℝ ∞ (fun z : ℂ => (2 : ℝ) / (Real.pi * bookRoundSphereDenominator z)) :=
    contDiff_const.div (contDiff_const.mul hD)
      (fun z => (mul_pos Real.pi_pos (bookRoundSphereDenominator_pos z)).ne')
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (literal_positive_sqrt_contDiffAt _ (div_pos (by norm_num)
    (mul_pos Real.pi_pos (bookRoundSphereDenominator_pos z)))).comp z hR.contDiffAt

def bookLevelActualChart (b k : Bool) :
    OpenPartialHomeomorph BookAuthorIntervalLevel (ℝ × ℂ) :=
  (bookLevelPhaseRatioChart b).trans
    ((bookPhaseClockChart k).prod (OpenPartialHomeomorph.refl ℂ))

theorem bookLevelActualChart_source (b k : Bool) (w : BookAuthorIntervalLevel) :
    w ∈ (bookLevelActualChart b k).source ↔
      w ∈ bookLevelWindow b ∧ bookUnitize (w.val (bookLevelBase b)) ∈ (bookPhaseClockChart k).source := by
  rw [bookLevelActualChart,OpenPartialHomeomorph.trans_source]
  change (_ ∧ (_ ∧ bookLevelRatio b w.val ∈ (univ : Set ℂ))) ↔ _
  simp only [mem_univ,and_true]
  rfl

def bookLevelAmbientClockRatio (b k : Bool) (w : C2) : ℝ × ℂ :=
  (bookPhaseClockChart k (bookUnitize (w (bookLevelBase b))),bookLevelRatio b w)

def bookLevelAmbientParameter (b k : Bool) (x : ℝ × ℂ) : C2 :=
  (bookLevelPhaseRatioParameter b (phaseChartParameter k x.1,x.2)).val

theorem bookLevelActualChart_apply (b k : Bool) (w : BookAuthorIntervalLevel) :
    bookLevelActualChart b k w = bookLevelAmbientClockRatio b k w.val := rfl

theorem bookLevelActualChart_symm_val (b k : Bool) (x : ℝ × ℂ) :
    ((bookLevelActualChart b k).symm x).val = bookLevelAmbientParameter b k x := rfl

theorem bookLevelAmbientClockRatio_contDiffAt (b k : Bool) (w : C2)
    (hw : w (bookLevelBase b) ≠ 0)
    (hs : bookUnitize (w (bookLevelBase b)) ∈ (bookPhaseClockChart k).source) :
    ContDiffAt ℝ ∞ (bookLevelAmbientClockRatio b k) w :=
  ((bookAmbientClock_contDiffAt k (w (bookLevelBase b)) hw hs).comp w
    (bookAuthorSlot (bookLevelBase b)).contDiff.contDiffAt).prodMk (bookLevelRatio_contDiffAt b w hw)

theorem bookLevelAmbientParameter_contDiff (b k : Bool) :
    ContDiff ℝ ∞ (bookLevelAmbientParameter b k) := by
  let R := fun x : ℝ × ℂ => (bookSphereAuthorSectionRadius x.2 : ℂ)
  let U := fun x : ℝ × ℂ => (phaseChartParameter k x.1).val
  have hR : ContDiff ℝ ∞ R :=
    Complex.ofRealCLM.contDiff.comp (bookLevelSectionRadius_contDiff.comp contDiff_snd)
  have hU : ContDiff ℝ ∞ U := (phaseChartParameter_contDiff k).comp contDiff_fst
  have hb : ContDiff ℝ ∞ (fun x : ℝ × ℂ => U x * R x) := hU.mul hR
  have ho : ContDiff ℝ ∞ (fun x : ℝ × ℂ => U x * R x * x.2) := hb.mul contDiff_snd
  apply contDiff_pi.mpr
  intro i
  cases b <;> fin_cases i
  · convert hb using 1
    funext x
    exact bookLevelPhaseRatioParameter_base false (phaseChartParameter k x.1,x.2)
  · convert ho using 1
    funext x
    exact bookLevelPhaseRatioParameter_other false (phaseChartParameter k x.1,x.2)
  · convert ho using 1
    funext x
    exact bookLevelPhaseRatioParameter_other true (phaseChartParameter k x.1,x.2)
  · convert hb using 1
    funext x
    exact bookLevelPhaseRatioParameter_base true (phaseChartParameter k x.1,x.2)

#print axioms bookComplexNorm_contDiffAt
#print axioms bookUnitizeValue_contDiffAt
#print axioms bookAmbientClock_contDiffAt
#print axioms bookLevelSectionRadius_contDiff
#print axioms bookLevelActualChart
#print axioms bookLevelActualChart_source
#print axioms bookLevelAmbientClockRatio_contDiffAt
#print axioms bookLevelAmbientParameter_contDiff
end CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
