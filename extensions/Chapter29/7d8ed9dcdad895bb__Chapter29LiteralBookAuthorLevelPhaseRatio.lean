import CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
import CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section

open Filter Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets

def bookLevelBase (b : Bool) : Fin 2 := if b then 1 else 0
def bookLevelOther (b : Bool) : Fin 2 := if b then 0 else 1
def bookLevelRatio (b : Bool) : C2 → ℂ := bookAuthorRatio (bookLevelBase b) (bookLevelOther b)

def bookLevelWindow (b : Bool) : Set BookAuthorIntervalLevel := {w | w.val (bookLevelBase b) ≠ 0}

theorem bookLevelWindow_open (b : Bool) : IsOpen (bookLevelWindow b) :=
  isOpen_ne_fun ((continuous_apply (bookLevelBase b)).comp continuous_subtype_val) continuous_const

theorem bookLevelWindow_cover (w : BookAuthorIntervalLevel) :
    w ∈ bookLevelWindow false ∨ w ∈ bookLevelWindow true := by
  by_contra! h
  have h₀ : w.val 0 = 0 := not_ne_iff.mp h.1
  have h₁ : w.val 1 = 0 := not_ne_iff.mp h.2
  have E := bookAuthorLevel_energy w
  rw [h₀,h₁] at E
  norm_num at E

private theorem bookLevelEnergy_slots (b : Bool) (w : BookAuthorIntervalLevel) :
    Real.pi * (normSq (w.val (bookLevelBase b)) + normSq (w.val (bookLevelOther b))) = 2 := by
  cases b
  · exact bookAuthorLevel_energy w
  · change Real.pi * (normSq (w.val 1) + normSq (w.val 0)) = 2
    rw [add_comm]
    exact bookAuthorLevel_energy w

def bookUnitizeValue (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem bookUnitizeValue_of_ne {z : ℂ} (hz : z ≠ 0) :
    bookUnitizeValue z = z / (‖z‖ : ℂ) := if_neg hz

theorem bookUnitizeValue_norm (z : ℂ) : ‖bookUnitizeValue z‖ = 1 := by
  by_cases hz : z = 0
  · simp [bookUnitizeValue,hz]
  · rw [bookUnitizeValue_of_ne hz,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

def bookUnitize (z : ℂ) : BookUnitPhase :=
  bookPhasePoint (bookUnitizeValue z) (bookUnitizeValue_norm z)

theorem bookUnitizeValue_continuousAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt bookUnitizeValue z := by
  have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hc : ContinuousAt (fun x : ℂ => x / (‖x‖ : ℂ)) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt hne
  apply hc.congr
  filter_upwards [(isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ)))).mem_nhds hz] with u hu
  exact (bookUnitizeValue_of_ne hu).symm

theorem bookUnitize_continuousAt {z : ℂ} (hz : z ≠ 0) : ContinuousAt bookUnitize z :=
  tendsto_subtype_rng.mpr (bookUnitizeValue_continuousAt hz)

theorem bookLevelRatio_continuousAt (b : Bool) {w : C2} (hw : w (bookLevelBase b) ≠ 0) :
    ContinuousAt (bookLevelRatio b) w :=
  (continuous_apply (bookLevelOther b)).continuousAt.div (continuous_apply (bookLevelBase b)).continuousAt hw

def bookLevelSection (b : Bool) (z : ℂ) : BookAuthorIntervalLevel :=
  if b then bookSouthAuthorSection z else bookNorthAuthorSection z

theorem bookLevelSection_at_base (b : Bool) (z : ℂ) :
    (bookLevelSection b z).val (bookLevelBase b) = (bookSphereAuthorSectionRadius z : ℂ) := by
  cases b <;> rfl

theorem bookLevelSection_at_other (b : Bool) (z : ℂ) :
    (bookLevelSection b z).val (bookLevelOther b) = (bookSphereAuthorSectionRadius z : ℂ)*z := by
  cases b <;> rfl

theorem bookLevelRadius_eq_base_norm (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) :
    bookSphereAuthorSectionRadius (bookLevelRatio b w.val) = ‖w.val (bookLevelBase b)‖ := by
  let z := bookLevelRatio b w.val
  let a := w.val (bookLevelBase b)
  have ha : a ≠ 0 := hw
  have hq : w.val (bookLevelOther b) = a*z := by
    change _ = a*(w.val (bookLevelOther b)/a)
    exact (mul_div_cancel₀ _ ha).symm
  have hE := bookLevelEnergy_slots b w
  rw [hq,Complex.normSq_mul,Complex.normSq_eq_norm_sq a] at hE
  have h : (Real.pi * bookRoundSphereDenominator z) * ‖a‖^2 = 2 := by
    calc
      _ = Real.pi * (‖a‖^2+‖a‖^2*normSq z) := by unfold bookRoundSphereDenominator; ring
      _ = 2 := hE
  have hr := bookSphereAuthorSectionRadius_sq z
  have hp := (mul_pos Real.pi_pos (bookRoundSphereDenominator_pos z)).ne'
  have hN2 : ‖a‖^2 = 2 / (Real.pi * bookRoundSphereDenominator z) :=
    (eq_div_iff hp).mpr (by rw [mul_comm]; exact h)
  have hR := bookSphereAuthorSectionRadius_pos z
  have hN := norm_nonneg a
  nlinarith

private theorem bookLevel_slots_ext {w v : C2} (b : Bool)
    (h₀ : w (bookLevelBase b) = v (bookLevelBase b))
    (h₁ : w (bookLevelOther b) = v (bookLevelOther b)) : w = v := by
  funext i
  cases b <;> fin_cases i <;> first | exact h₀ | exact h₁

def bookLevelPhaseRatioParameter (b : Bool) (u : BookUnitPhase × ℂ) : BookAuthorIntervalLevel :=
  ⟨u.1.val • (bookLevelSection b u.2).val,(bookAuthorLevel_iff_energy _).mpr (by
    change Real.pi * (normSq (u.1.val*(bookLevelSection b u.2).val 0)
      + normSq (u.1.val*(bookLevelSection b u.2).val 1)) = 2
    rw [Complex.normSq_mul,Complex.normSq_mul,bookPhase_normSq,one_mul,one_mul]
    exact bookAuthorLevel_energy (bookLevelSection b u.2))⟩

theorem bookLevelPhaseRatioParameter_base (b : Bool) (u : BookUnitPhase × ℂ) :
    (bookLevelPhaseRatioParameter b u).val (bookLevelBase b) =
      u.1.val * (bookSphereAuthorSectionRadius u.2 : ℂ) := by
  change u.1.val * (bookLevelSection b u.2).val (bookLevelBase b) = _
  rw [bookLevelSection_at_base]

theorem bookLevelPhaseRatioParameter_other (b : Bool) (u : BookUnitPhase × ℂ) :
    (bookLevelPhaseRatioParameter b u).val (bookLevelOther b) =
      u.1.val * (bookSphereAuthorSectionRadius u.2 : ℂ) * u.2 := by
  change u.1.val * (bookLevelSection b u.2).val (bookLevelOther b) = _
  rw [bookLevelSection_at_other,mul_assoc]

theorem bookLevelPhaseRatioParameter_mem (b : Bool) (u : BookUnitPhase × ℂ) :
    bookLevelPhaseRatioParameter b u ∈ bookLevelWindow b := by
  change (bookLevelPhaseRatioParameter b u).val (bookLevelBase b) ≠ 0
  rw [bookLevelPhaseRatioParameter_base]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [bookPhase_norm]; norm_num))
    (bookSphereAuthorSectionRadius_complex_ne u.2)

def bookLevelPhaseRatioReadout (b : Bool) (w : BookAuthorIntervalLevel) : BookUnitPhase × ℂ :=
  (bookUnitize (w.val (bookLevelBase b)),bookLevelRatio b w.val)

theorem bookLevelPhaseRatioReadout_parameter (b : Bool) (u : BookUnitPhase × ℂ) :
    bookLevelPhaseRatioReadout b (bookLevelPhaseRatioParameter b u) = u := by
  have hmem := bookLevelPhaseRatioParameter_mem b u
  have hn : (u.1.val * (bookSphereAuthorSectionRadius u.2 : ℂ)) ≠ 0 := by
    change (bookLevelPhaseRatioParameter b u).val (bookLevelBase b) ≠ 0 at hmem
    rwa [bookLevelPhaseRatioParameter_base] at hmem
  apply Prod.ext
  · apply Subtype.ext
    change bookUnitizeValue ((bookLevelPhaseRatioParameter b u).val (bookLevelBase b)) = u.1.val
    rw [bookLevelPhaseRatioParameter_base,bookUnitizeValue_of_ne hn,norm_mul,bookPhase_norm,one_mul,
      Complex.norm_real,Real.norm_of_nonneg (bookSphereAuthorSectionRadius_pos u.2).le]
    exact mul_div_cancel_right₀ _ (bookSphereAuthorSectionRadius_complex_ne u.2)
  · change (bookLevelPhaseRatioParameter b u).val (bookLevelOther b) /
      (bookLevelPhaseRatioParameter b u).val (bookLevelBase b) = u.2
    rw [bookLevelPhaseRatioParameter_base,bookLevelPhaseRatioParameter_other]
    exact mul_div_cancel_left₀ _ hn

theorem bookLevelPhaseRatioParameter_readout (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) :
    bookLevelPhaseRatioParameter b (bookLevelPhaseRatioReadout b w) = w := by
  apply Subtype.ext
  apply bookLevel_slots_ext b
  · rw [bookLevelPhaseRatioParameter_base]
    change bookUnitizeValue (w.val (bookLevelBase b)) *
      (bookSphereAuthorSectionRadius (bookLevelRatio b w.val) : ℂ) = _
    rw [bookUnitizeValue_of_ne hw,bookLevelRadius_eq_base_norm b w hw]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
  · rw [bookLevelPhaseRatioParameter_other]
    change bookUnitizeValue (w.val (bookLevelBase b)) *
      (bookSphereAuthorSectionRadius (bookLevelRatio b w.val) : ℂ) * bookLevelRatio b w.val = _
    rw [bookUnitizeValue_of_ne hw,bookLevelRadius_eq_base_norm b w hw,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
    change w.val (bookLevelBase b) * (w.val (bookLevelOther b) / w.val (bookLevelBase b)) = _
    exact mul_div_cancel₀ _ hw

theorem bookLevelSectionRadius_continuous : Continuous bookSphereAuthorSectionRadius := by
  unfold bookSphereAuthorSectionRadius bookRoundSphereDenominator
  exact (continuous_const.div (continuous_const.mul
    (continuous_const.add Complex.continuous_normSq)) (fun z =>
      (mul_pos Real.pi_pos (bookRoundSphereDenominator_pos z)).ne')).sqrt

theorem bookLevelPhaseRatioParameter_continuous (b : Bool) :
    Continuous (bookLevelPhaseRatioParameter b) := by
  let R := fun u : BookUnitPhase × ℂ => (bookSphereAuthorSectionRadius u.2 : ℂ)
  have hR : Continuous R :=
    Complex.continuous_ofReal.comp (bookLevelSectionRadius_continuous.comp continuous_snd)
  have hb : Continuous (fun u : BookUnitPhase × ℂ => u.1.val * R u) :=
    (continuous_subtype_val.comp continuous_fst).mul hR
  have ho : Continuous (fun u : BookUnitPhase × ℂ => u.1.val * R u * u.2) :=
    hb.mul continuous_snd
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases b <;> fin_cases i
  · convert hb using 1
    funext u
    exact bookLevelPhaseRatioParameter_base false u
  · convert ho using 1
    funext u
    exact bookLevelPhaseRatioParameter_other false u
  · convert ho using 1
    funext u
    exact bookLevelPhaseRatioParameter_other true u
  · convert hb using 1
    funext u
    exact bookLevelPhaseRatioParameter_base true u

/-- True inherited-topology product of the original nonzero pivot window
with its phase and unmodified ratio. The inverse uses the author's positive
real section and the actual common phase multiplication. -/
def bookLevelPhaseRatioChart (b : Bool) :
    OpenPartialHomeomorph BookAuthorIntervalLevel (BookUnitPhase × ℂ) where
  toFun := bookLevelPhaseRatioReadout b
  invFun := bookLevelPhaseRatioParameter b
  source := bookLevelWindow b
  target := univ
  map_source' _ _ := trivial
  map_target' u _ := bookLevelPhaseRatioParameter_mem b u
  left_inv' w hw := bookLevelPhaseRatioParameter_readout b w hw
  right_inv' u _ := bookLevelPhaseRatioReadout_parameter b u
  open_source := bookLevelWindow_open b
  open_target := isOpen_univ
  continuousOn_toFun w hw := by
    have he : ContinuousAt (fun v : BookAuthorIntervalLevel => v.val (bookLevelBase b)) w :=
      ((continuous_apply (bookLevelBase b)).comp continuous_subtype_val).continuousAt
    have h₀ : ContinuousAt (fun v : BookAuthorIntervalLevel => bookUnitize (v.val (bookLevelBase b))) w :=
      ContinuousAt.comp' (f := fun v : BookAuthorIntervalLevel => v.val (bookLevelBase b))
        (g := bookUnitize) (x := w) (bookUnitize_continuousAt hw) he
    have h₁ : ContinuousAt (fun v : BookAuthorIntervalLevel => bookLevelRatio b v.val) w :=
      ContinuousAt.comp' (f := (Subtype.val : BookAuthorIntervalLevel → C2))
        (g := bookLevelRatio b) (x := w) (bookLevelRatio_continuousAt b hw) continuous_subtype_val.continuousAt
    exact (h₀.prodMk h₁).continuousWithinAt
  continuousOn_invFun := (bookLevelPhaseRatioParameter_continuous b).continuousOn

#print axioms bookLevelWindow_cover
#print axioms bookUnitize_continuousAt
#print axioms bookLevelRadius_eq_base_norm
#print axioms bookLevelPhaseRatioParameter_readout
#print axioms bookLevelPhaseRatioReadout_parameter
#print axioms bookLevelPhaseRatioChart
end CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
