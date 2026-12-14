import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.ContinuousMap.Algebra

/-! The compact torus has smooth scalar probes, defined by the genuine
smooth periodic lift to its angular covering. The topology for
continuity of evaluation is the subspace compact-open topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff
namespace CannasHarness.Smooth.Ch25ActualSmoothDual

abbrev FlatTorus := Real.Angle × Real.Angle

theorem flatTorus_compact : CompactSpace FlatTorus := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  letI : CompactSpace Real.Angle :=
    inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  infer_instance

def angularCover (x : ℝ × ℝ) : FlatTorus := ((x.1 : Real.Angle),(x.2 : Real.Angle))

theorem angularCover_continuous : Continuous angularCover :=
  (Real.Angle.continuous_coe.comp continuous_fst).prodMk
    (Real.Angle.continuous_coe.comp continuous_snd)

def origin : FlatTorus := (0,0)

def SmoothTorusTests : Submodule ℝ C(FlatTorus,ℝ) where
  carrier := {f | ContDiff ℝ ∞ (fun x => f (angularCover x))}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ))
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ (fun z => f (angularCover z)) at hf
    change ContDiff ℝ ∞ (fun z => g (angularCover z)) at hg
    exact hf.add hg
  smul_mem' c f hf := by
    change ContDiff ℝ ∞ (fun z => f (angularCover z)) at hf
    exact (contDiff_const (c := c)).smul hf

def originEvaluation : (SmoothTorusTests : Type) →L[ℝ] ℝ where
  toFun f := f.val origin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMap.evalCLM ℝ origin).continuous.comp continuous_subtype_val

theorem originEvaluation_apply (f : SmoothTorusTests) : originEvaluation f = f.val origin := rfl

private def angleHeight (x : Real.Angle) : ℝ := (1 + Real.Angle.cos x) / 2

private theorem angleHeight_continuous : Continuous angleHeight :=
  (continuous_const.add Real.Angle.continuous_cos).div_const 2

private theorem angleHeight_nonneg (x : Real.Angle) : 0 ≤ angleHeight x := by
  induction x using Real.Angle.induction_on with
  | h t =>
    change 0 ≤ (1 + Real.cos t)/2
    linarith [Real.neg_one_le_cos t]

private theorem angleHeight_le_one (x : Real.Angle) : angleHeight x ≤ 1 := by
  induction x using Real.Angle.induction_on with
  | h t =>
    change (1 + Real.cos t)/2 ≤ 1
    linarith [Real.cos_le_one t]

private theorem angleHeight_one_iff (x : Real.Angle) : angleHeight x = 1 ↔ x = 0 := by
  unfold angleHeight
  have h : (1 + Real.Angle.cos x) / 2 = 1 ↔ Real.Angle.cos x = 1 := by
    constructor <;> intro h <;> linarith
  rw [h,← Real.Angle.cos_zero,Real.Angle.cos_eq_iff_eq_or_eq_neg,neg_zero,or_self]

def height (p : FlatTorus) : ℝ := angleHeight p.1 * angleHeight p.2

theorem height_nonneg (p : FlatTorus) : 0 ≤ height p :=
  mul_nonneg (angleHeight_nonneg _) (angleHeight_nonneg _)

theorem height_le_one (p : FlatTorus) : height p ≤ 1 := by
  calc
    height p ≤ angleHeight p.1 * 1 :=
      mul_le_mul_of_nonneg_left (angleHeight_le_one _) (angleHeight_nonneg _)
    _ ≤ 1 := by simpa only [mul_one] using angleHeight_le_one p.1

theorem height_origin : height origin = 1 := by
  have h := (angleHeight_one_iff 0).mpr rfl
  change angleHeight 0 * angleHeight 0 = 1
  rw [h,mul_one]

theorem height_lt_one_off_origin {p : FlatTorus} (hp : p ≠ origin) : height p < 1 := by
  by_cases h : p.1 = 0
  · have h' : p.2 ≠ 0 := fun he => hp (Prod.ext h he)
    have hlt := lt_of_le_of_ne (angleHeight_le_one p.2) ((angleHeight_one_iff _).not.mpr h')
    change angleHeight p.1 * angleHeight p.2 < 1
    rwa [(angleHeight_one_iff _).mpr h,one_mul]
  · calc
      height p ≤ angleHeight p.1 * 1 :=
        mul_le_mul_of_nonneg_left (angleHeight_le_one _) (angleHeight_nonneg _)
      _ < 1 := by
        rw [mul_one]
        exact lt_of_le_of_ne (angleHeight_le_one _) ((angleHeight_one_iff _).not.mpr h)

def peak (n : ℕ) : C(FlatTorus,ℝ) :=
  ⟨fun p => height p ^ n,
    (((angleHeight_continuous.comp continuous_fst).mul
      (angleHeight_continuous.comp continuous_snd))).pow n⟩

theorem peakSmooth (n : ℕ) : peak n ∈ SmoothTorusTests := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    (((1 + Real.cos p.1) / 2) * ((1 + Real.cos p.2) / 2)) ^ n)
  have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.2) :=
    Real.contDiff_cos.comp contDiff_snd
  exact (((contDiff_const.add hf).div_const 2).mul ((contDiff_const.add hg).div_const 2)).pow n

theorem peak_nonneg (n : ℕ) (p : FlatTorus) : 0 ≤ peak n p :=
  pow_nonneg (height_nonneg p) n

theorem peak_le_one (n : ℕ) (p : FlatTorus) : peak n p ≤ 1 :=
  pow_le_one₀ (height_nonneg p) (height_le_one p)

theorem peak_origin (n : ℕ) : peak n origin = 1 := by
  change height origin ^ n = 1
  rw [height_origin,one_pow]

#print axioms flatTorus_compact
#print axioms angularCover_continuous
#print axioms originEvaluation_apply
#print axioms height_lt_one_off_origin
#print axioms peakSmooth
#print axioms peak_le_one
#print axioms peak_origin
end CannasHarness.Smooth.Ch25ActualSmoothDual
