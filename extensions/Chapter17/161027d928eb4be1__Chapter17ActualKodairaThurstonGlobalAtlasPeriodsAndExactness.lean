import CannasHarness.Chapter17ActualKodairaThurstonCompatibleAtlasCoordinateForms
import CannasHarness.Chapter17ActualKodairaThurstonActualIntegralWinding
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The actual coordinate one-forms are independent modulo exact
one-forms: use the real one-variable fundamental theorem on true
projected affine deck loops and the verified winding readout. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

def ktRealDeckArc (x y : Phase) (t : ℝ) : Phase := x + t • (y - x)

@[simp] theorem ktRealDeckArc_zero (x y : Phase) : ktRealDeckArc x y 0 = x := by
  simp [ktRealDeckArc]

@[simp] theorem ktRealDeckArc_one (x y : Phase) : ktRealDeckArc x y 1 = y := by
  simp [ktRealDeckArc]

theorem ktRealDeckArc_hasDerivAt (x y : Phase) (t : ℝ) :
    HasDerivAt (ktRealDeckArc x y) (y - x) t := by
  simpa only [ktRealDeckArc,one_smul] using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)

theorem ktRealDeckArc_continuous (x y : Phase) : Continuous (ktRealDeckArc x y) :=
  continuous_iff_continuousAt.2 fun t => (ktRealDeckArc_hasDerivAt x y t).continuousAt

def ktRealNativeDeckPath (x : Phase) (γ : PrintedGamma) : Path x (γ • x) :=
  ⟨⟨fun t : I => ktRealDeckArc x (γ • x) t,
    (ktRealDeckArc_continuous x (γ • x)).comp continuous_subtype_val⟩,
    ktRealDeckArc_zero x (γ • x),ktRealDeckArc_one x (γ • x)⟩

def ktActualProjectedDeckLoop (x : Phase) (γ : PrintedGamma) :
    Path (ktProjection x) (ktProjection x) :=
  ((ktRealNativeDeckPath x γ).map ktProjection_isOpenQuotientMap.continuous).cast rfl
    (ktProjection_smul γ x).symm

theorem ktActualProjectedDeckLoop_label (x : Phase) (γ : PrintedGamma) :
    ktBasedLoopLabel x rfl (ktActualProjectedDeckLoop x γ) = γ :=
  ktBasedLoopLabel_of_nativeLift x rfl (ktActualProjectedDeckLoop x γ) γ
    (ktRealNativeDeckPath x γ) (fun _ => rfl)

def ktActualDeckClock (x : Phase) (γ : PrintedGamma) : ℝ → ActualKTQuotient :=
  ktProjection ∘ ktRealDeckArc x (γ • x)

theorem ktCoordinateCovector_deck_difference (c : KTFormWeights) (x : Phase) (γ : PrintedGamma) :
    ktRealCoordinateCovector c (γ • x - x) =
      ktFormPairing c (ktIntegralTripleCast (deckReadout γ).toAdd) := by
  calc
    _ = ktFormPairing c (ktWindingCoordinates (γ • x) - ktWindingCoordinates x) := rfl
    _ = _ := by rw [ktWindingCoordinates_smul,add_sub_cancel_left]

theorem ktCoordinateChartPrimitive_fderiv_comp (c : KTFormWeights) (z : Phase) :
    (fderiv ℝ (ktCoordinateChartPrimitive c) (ktComplexCoordinates z)).comp
      (fderiv ℝ ktComplexCoordinates z) = ktRealCoordinateCovector c := by
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hκ := ((ktComplexCoordinates_realContDiff ω).differentiable hn z).hasFDerivAt
  have hP := ((ktCoordinateChartPrimitive_contDiff c ω).differentiable hn (ktComplexCoordinates z)).hasFDerivAt
  have h := hP.comp z hκ
  have he : ktCoordinateChartPrimitive c ∘ ktComplexCoordinates = (ktRealCoordinateCovector c : Phase → ℝ) := by
    funext t
    change ktRealCoordinateCovector c (ktRealCoordinates (ktComplexCoordinates t)) = _
    rw [ktComplexCoordinates_leftInverse t]
  rw [he] at h
  exact h.unique (ktRealCoordinateCovector c).hasFDerivAt

/-- Chartwise exactness for the original atlas, with a single actual global
real function and its ordinary derivative in every actual inverse chart. -/
def KTAtlasIsPrimitive (f : ActualKTQuotient → ℝ) (α : KTNativeOneForm) : Prop :=
  ∀ (x : Phase) (w : KTComplex), w ∈ (ktComplexChart x).target →
    DifferentiableAt ℝ (f ∘ (ktComplexChart x).symm) w ∧
    fderiv ℝ (f ∘ (ktComplexChart x).symm) w = ktActualChartFormCoefficients α x w

theorem ktActualPrimitive_pullback_derivative (c : KTFormWeights) (f : ActualKTQuotient → ℝ)
    (he : KTAtlasIsPrimitive f (ktActualCoordinateForm c))
    (z : Phase) : HasFDerivAt (f ∘ ktProjection) (ktRealCoordinateCovector c) z := by
  have hz : ktComplexCoordinates z ∈ (ktComplexChart z).target := by
    rw [ktComplexChart_target]
    change ktRealCoordinates (ktComplexCoordinates z) ∈ ktLocalCube z
    rw [ktComplexCoordinates_leftInverse z]
    exact ktLocalCube_self z
  have hf := he z (ktComplexCoordinates z) hz
  have hd := hf.1.hasFDerivAt
  rw [hf.2,ktActualCoordinateChartCoefficients_eq_fderiv c z hz] at hd
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hκ := ((ktComplexCoordinates_realContDiff ω).differentiable hn z).hasFDerivAt
  have hh := hd.comp z hκ
  have hπ : (f ∘ (ktComplexChart z).symm) ∘ ktComplexCoordinates = f ∘ ktProjection := by
    funext t
    change f ((ktComplexChart z).symm (ktComplexCoordinates t)) = f (ktProjection t)
    rw [ktComplexChart_symm_apply,ktComplexCoordinates_leftInverse t]
  rw [hπ,ktCoordinateChartPrimitive_fderiv_comp c z] at hh
  exact hh

/-- Relate the weight pairing on the actual lifted velocity to the
verified winding of every real lift of the true projected loop. -/
theorem ktProjectedDeckLoop_velocity_period (c : KTFormWeights) (x : Phase) (γ : PrintedGamma)
    (P : C(I,KTRealTriple))
    (hP : ∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (ktActualProjectedDeckLoop x γ r)) :
    ktRealCoordinateCovector c (γ • x - x) = ktFormPairing c (P 1 - P 0) := by
  rw [ktActualLoop_anyPeriodLift_displacement x rfl _ P hP,ktActualLoopIntegralReadout_class,
    ktActualProjectedDeckLoop_label]
  exact ktCoordinateCovector_deck_difference c x γ


theorem ktOriginalChartProjection_eventually (z : Phase) :
    ktComplexChart z ∘ ktProjection =ᶠ[𝓝 z] ktComplexCoordinates := by
  filter_upwards [(ktLocalCube_isOpen z).mem_nhds (ktLocalCube_self z)] with p hp
  have hw : ktComplexCoordinates p ∈ (ktComplexChart z).target := by
    rw [ktComplexChart_target]
    change ktRealCoordinates (ktComplexCoordinates p) ∈ ktLocalCube z
    rwa [ktComplexCoordinates_leftInverse p]
  have he := ktComplexChart_projection_on_target z hw
  rw [ktComplexCoordinates_leftInverse p] at he
  exact he

theorem ktActualCoverChartForm_pullback (c : KTFormWeights) (z : Phase) :
    (ktActualChartFormCoefficients (ktActualCoordinateForm c) z (ktComplexCoordinates z)).comp
      (fderiv ℝ (ktComplexChart z ∘ ktProjection) z) = ktRealCoordinateCovector c := by
  have hz : ktComplexCoordinates z ∈ (ktComplexChart z).target := by
    rw [ktComplexChart_target]
    change ktRealCoordinates (ktComplexCoordinates z) ∈ ktLocalCube z
    rw [ktComplexCoordinates_leftInverse z]
    exact ktLocalCube_self z
  rw [ktActualCoordinateChartCoefficients_eq_fderiv c z hz,
    (ktOriginalChartProjection_eventually z).fderiv_eq]
  exact ktCoordinateChartPrimitive_fderiv_comp c z

/-- The real time derivative of the true projected deck clock is read
in the actual chart centered at its covering point, not in a proxy. -/
theorem ktActualForm_on_deck_clock_in_chart (c : KTFormWeights) (x : Phase)
    (γ : PrintedGamma) (t : ℝ) (P : C(I,KTRealTriple))
    (hP : ∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (ktActualProjectedDeckLoop x γ r)) :
    let z := ktRealDeckArc x (γ • x) t
    ktActualChartFormCoefficients (ktActualCoordinateForm c) z (ktComplexCoordinates z)
      (deriv (ktComplexChart z ∘ ktActualDeckClock x γ) t) = ktFormPairing c (P 1 - P 0) := by
  intro z
  let a := ktRealDeckArc x (γ • x)
  have ha : Tendsto a (𝓝 t) (𝓝 z) := (ktRealDeckArc_hasDerivAt x (γ • x) t).continuousAt
  have he : ktComplexChart z ∘ ktActualDeckClock x γ =ᶠ[𝓝 t] ktComplexCoordinates ∘ a :=
    (ktOriginalChartProjection_eventually z).comp_tendsto ha
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hdκ := ((ktComplexCoordinates_realContDiff ω).differentiable hn z).hasFDerivAt
  have hd : deriv (ktComplexCoordinates ∘ a) t =
      fderiv ℝ ktComplexCoordinates z (γ • x - x) :=
    (hdκ.comp_hasDerivAt t (ktRealDeckArc_hasDerivAt x (γ • x) t)).deriv
  rw [he.deriv_eq,hd]
  have hh := congrArg (fun D : Phase →L[ℝ] ℝ => D (γ • x - x))
    (ktActualCoverChartForm_pullback c z)
  rw [(ktOriginalChartProjection_eventually z).fderiv_eq] at hh
  exact hh.trans (ktProjectedDeckLoop_velocity_period c x γ P hP)

/-- Ordinary one-variable mean-value theorem, on the literal real
clock of one genuine projected deck loop. No integration comparison
with singular cohomology is used. -/
theorem ktActualPrimitive_deck_loop_delta (c : KTFormWeights) (f : ActualKTQuotient → ℝ)
    (he : KTAtlasIsPrimitive f (ktActualCoordinateForm c))
    (x : Phase) (γ : PrintedGamma) :
    f (ktActualProjectedDeckLoop x γ 1) - f (ktActualProjectedDeckLoop x γ 0) =
      ktFormPairing c (ktIntegralTripleCast (deckReadout γ).toAdd) := by
  let g : ℝ → ℝ := f ∘ ktActualDeckClock x γ
  let k : ℝ := ktRealCoordinateCovector c (γ • x - x)
  have hD (t : ℝ) : HasDerivAt g k t :=
    (ktActualPrimitive_pullback_derivative c f he
      (ktRealDeckArc x (γ • x) t)).comp_hasDerivAt t (ktRealDeckArc_hasDerivAt x (γ • x) t)
  have hZ (t : ℝ) : HasDerivAt (fun s : ℝ => g s - k * s) 0 t := by
    simpa only [sub_self] using! (hD t).sub (hasDerivAt_const_mul (x := t) k)
  have eqn := is_const_of_deriv_eq_zero (fun t => (hZ t).differentiableAt)
    (fun t => (hZ t).deriv) (1 : ℝ) (0 : ℝ)
  have h : g 1 - g 0 = k := by
    change g 1 - k * 1 = g 0 - k * 0 at eqn
    linarith
  exact h.trans (ktCoordinateCovector_deck_difference c x γ)

/-- No nonzero real linear combination of the three actual forms is the
differential of a global function, even allowing all differentiable
primitives. This is linear independence modulo exactness, not spanning. -/
theorem ktActualCoordinateForms_independent_mod_exact (c : KTFormWeights) (f : ActualKTQuotient → ℝ)
    (he : KTAtlasIsPrimitive f (ktActualCoordinateForm c)) :
    c = 0 := by
  have hzero (n : Triple) : ktFormPairing c (ktIntegralTripleCast n) = 0 := by
    obtain ⟨γ,hγ⟩ := actual_printedGamma_readout_surjective (Multiplicative.ofAdd n)
    have hd := ktActualPrimitive_deck_loop_delta c f he (0 : Phase) γ
    rw [(ktActualProjectedDeckLoop (0 : Phase) γ).target,
      (ktActualProjectedDeckLoop (0 : Phase) γ).source,sub_self,hγ] at hd
    exact hd.symm
  apply Prod.ext
  · simpa [ktFormPairing,ktIntegralTripleCast] using hzero (1,0,0)
  · apply Prod.ext
    · simpa [ktFormPairing,ktIntegralTripleCast] using hzero (0,1,0)
    · simpa [ktFormPairing,ktIntegralTripleCast] using hzero (0,0,1)

theorem ktActualCoordinateForm_linear_combination (c : KTFormWeights) (q : ActualKTQuotient) :
    ktActualCoordinateForm c q = c.1 • ktActualDX1 q + c.2.1 • ktActualDY2 q + c.2.2 • ktActualDY1 q := by
  let w := chartAt KTComplex q q
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have h (b : KTFormWeights) :
      fderiv ℝ (ktCoordinateChartPrimitive b) w =
        (ktRealCoordinateCovector b).comp (fderiv ℝ ktRealCoordinates w) :=
    ((ktRealCoordinateCovector b).hasFDerivAt.comp w
      (((ktRealCoordinates_realContDiff ω).differentiable hn w).hasFDerivAt)).fderiv
  change fderiv ℝ (ktCoordinateChartPrimitive c) w =
    c.1 • fderiv ℝ (ktCoordinateChartPrimitive (1,0,0)) w +
    c.2.1 • fderiv ℝ (ktCoordinateChartPrimitive (0,1,0)) w +
    c.2.2 • fderiv ℝ (ktCoordinateChartPrimitive (0,0,1)) w
  rw [h c,h (1,0,0),h (0,1,0),h (0,0,1)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ktRealCoordinateCovector_apply,ktFormPairing,smul_eq_mul,one_mul,zero_mul,zero_add,add_zero]

theorem ktActualThreeClosedForms_independent_mod_exact (a b c : ℝ) (f : ActualKTQuotient → ℝ)
    (he : KTAtlasIsPrimitive f
      (fun q => a • ktActualDX1 q + b • ktActualDY2 q + c • ktActualDY1 q)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hfun : (ktActualCoordinateForm (a,b,c) : KTNativeOneForm) =
      fun q => a • ktActualDX1 q + b • ktActualDY2 q + c • ktActualDY1 q :=
    funext (ktActualCoordinateForm_linear_combination (a,b,c))
  have h := ktActualCoordinateForms_independent_mod_exact (a,b,c) f (hfun.symm ▸ he)
  exact ⟨congrArg Prod.fst h,
    congrArg (fun d : KTFormWeights => d.2.1) h,congrArg (fun d : KTFormWeights => d.2.2) h⟩

#print axioms ktActualProjectedDeckLoop_label
#print axioms ktProjectedDeckLoop_velocity_period
#print axioms ktActualCoverChartForm_pullback
#print axioms ktActualForm_on_deck_clock_in_chart
#print axioms ktActualPrimitive_pullback_derivative
#print axioms ktActualPrimitive_deck_loop_delta
#print axioms ktActualCoordinateForm_linear_combination
#print axioms ktActualThreeClosedForms_independent_mod_exact

end CannasHarness.Ch17ActualKodairaThurston
