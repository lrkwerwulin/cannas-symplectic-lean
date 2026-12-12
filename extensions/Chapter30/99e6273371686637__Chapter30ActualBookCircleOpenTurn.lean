import CannasHarness.Chapter30ActualBookCirclePeriodOne
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Canonical actual period-one cut for the density proof. The
smooth branch on the original punctured Circle is the principal
arg of the negative point, shifted and normalized to (0,1).
This constructs the smooth inverse in the unchanged stock atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IK" => 𝓘(ℝ,ℂ)
attribute [local instance] finrank_real_complex_fact'

/-- The actual full period-one cut in the real parameter. -/
def actualBookOpenTurn : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩

/-- Remove only the identity, not an arbitrary positive-length arc. -/
def actualBookCircleCut : Opens Circle :=
  ⟨({(1:Circle)} : Set Circle)ᶜ,isClosed_singleton.isOpen_compl⟩

/-- Formula for the actual angle inverse on the cut. -/
def actualBookCutAngle (z : Circle) : ℝ :=
  (Complex.arg (-(z:ℂ))+Real.pi)/(2*Real.pi)

theorem actual_circle_exp_pi_is_neg_one : Circle.exp Real.pi=(-1:Circle) := by
  apply Subtype.ext
  change (Circle.exp Real.pi : ℂ)=-1
  rw [Circle.coe_exp,Complex.exp_pi_mul_I]

theorem actual_book_circle_neg_mem_slitPlane (z : Circle) (hz : z≠1) :
    -(z:ℂ)∈Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_,neg_ne_zero.mpr (Circle.coe_ne_zero z)⟩
  intro h
  have he : Circle.exp (Complex.arg (-(z:ℂ)))=-z := by
    simpa only [Circle.coe_neg] using Circle.exp_arg (-z)
  rw [h,actual_circle_exp_pi_is_neg_one] at he
  exact hz (by simpa using congrArg Neg.neg he.symm)

theorem actual_book_cut_angle_mem_turn (z : Circle) (hz : z≠1) :
    actualBookCutAngle z∈actualBookOpenTurn := by
  have hn := (Complex.mem_slitPlane_iff_arg.mp
    (actual_book_circle_neg_mem_slitPlane z hz)).1
  have hlo := Complex.neg_pi_lt_arg (-(z:ℂ))
  have hhi := lt_of_le_of_ne (Complex.arg_le_pi (-(z:ℂ))) hn
  change 0<(Complex.arg (-(z:ℂ))+Real.pi)/(2*Real.pi) ∧
    (Complex.arg (-(z:ℂ))+Real.pi)/(2*Real.pi)<1
  exact ⟨div_pos (by linarith) (by positivity),(div_lt_iff₀ (by positivity)).2 (by linarith)⟩

theorem actual_book_circle_exp_on_turn_ne_one (t : ℝ) (ht : t∈actualBookOpenTurn) :
    actualBookCircleExp t≠1 := by
  intro h
  obtain ⟨k,hk⟩ := (actual_book_circle_exp_eq_one_iff t).mp h
  have h1 : (0:ℝ)<(k:ℝ) := hk ▸ ht.1
  have h2 : (k:ℝ)<(1:ℝ) := hk ▸ ht.2
  have h1' : (0:ℤ)<k := by exact_mod_cast h1
  have h2' : k<(1:ℤ) := by exact_mod_cast h2
  omega

theorem actual_book_exp_cut_angle (z : Circle) :
    actualBookCircleExp (actualBookCutAngle z)=z := by
  have hp : (2:ℝ)*Real.pi≠0 := by positivity
  have ha : Circle.exp (Complex.arg (-(z:ℂ)))=-z := by
    simpa only [Circle.coe_neg] using Circle.exp_arg (-z)
  change Circle.exp (2*Real.pi*((Complex.arg (-(z:ℂ))+Real.pi)/(2*Real.pi)))=z
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hp,Circle.exp_add,ha,actual_circle_exp_pi_is_neg_one]
  apply Subtype.ext
  simp

theorem actual_book_cut_angle_exp (t : ℝ) (ht : t∈actualBookOpenTurn) :
    actualBookCutAngle (actualBookCircleExp t)=t := by
  have hpi : 0<(2:ℝ)*Real.pi := by positivity
  have hva : 0 < (2*Real.pi)*t := mul_pos hpi ht.1
  have hvb : (2*Real.pi)*t < (2*Real.pi)*1 := mul_lt_mul_of_pos_left ht.2 hpi
  have hlow : -Real.pi<2*Real.pi*t-Real.pi := by linarith
  have hhigh : 2*Real.pi*t-Real.pi≤Real.pi := by linarith
  have hshift : Circle.exp (2*Real.pi*t-Real.pi)=-actualBookCircleExp t := by
    calc
      Circle.exp (2*Real.pi*t-Real.pi)=Circle.exp ((2*Real.pi*t+Real.pi)-2*Real.pi) := by
        congr 1
        ring
      _=Circle.exp (2*Real.pi*t+Real.pi) := Circle.exp_sub_two_pi _
      _=-actualBookCircleExp t := by
        rw [Circle.exp_add,actual_circle_exp_pi_is_neg_one]
        apply Subtype.ext
        simp [actualBookCircleExp]
  have ha : Complex.arg (-(actualBookCircleExp t:ℂ))=2*Real.pi*t-Real.pi := by
    rw [←Circle.coe_neg,←hshift,Circle.arg_exp hlow hhigh]
  change (Complex.arg (-(actualBookCircleExp t:ℂ))+Real.pi)/(2*Real.pi)=t
  rw [ha,sub_add_cancel,mul_comm,mul_div_cancel_right₀ _ hpi.ne']

/-- The actual negative cut is in the complex slit plane, so its
argument is the imaginary part of the genuine smooth logarithm. -/
theorem actual_book_cut_angle_smooth_at (z : Circle) (hz : z≠1) :
    ContMDiffAt IC IR ∞ actualBookCutAngle z := by
  let f : Circle→ℂ := fun q => -(q:ℂ)
  have hf : ContMDiff IC IK ∞ f :=
    contDiff_neg.contMDiff.comp (contMDiff_coe_sphere : ContMDiff IC IK ∞ (fun q : Circle => (q:ℂ)))
  have hl : ContDiffAt ℂ ∞ Complex.log (f z) :=
    Complex.contDiffAt_log (actual_book_circle_neg_mem_slitPlane z hz)
  have hl' : ContMDiffAt IK IK ∞ Complex.log (f z) :=
    (hl.restrict_scalars ℝ).contMDiffAt
  have hi : ContMDiff IK IR ∞ Complex.imCLM := Complex.imCLM.contDiff.contMDiff
  let s : ℝ→ℝ := fun u => (u+Real.pi)/(2*Real.pi)
  have hs : ContMDiff IR IR ∞ s := ((contDiff_id.add contDiff_const).div_const _).contMDiff
  have hE : actualBookCutAngle=s ∘ (Complex.imCLM ∘ (Complex.log ∘ f)) := by
    funext x
    simp only [actualBookCutAngle,Function.comp_def,f,s,Complex.imCLM_apply,Complex.log_im]
  rw [hE]
  exact hs.contMDiffAt.comp z (hi.contMDiffAt.comp z (hl'.comp z hf.contMDiffAt))

def actualBookOpenTurnExp (t : actualBookOpenTurn) : actualBookCircleCut :=
  ⟨actualBookCircleExp t,actual_book_circle_exp_on_turn_ne_one t t.2⟩

def actualBookOpenTurnInverse (z : actualBookCircleCut) : actualBookOpenTurn :=
  ⟨actualBookCutAngle z,actual_book_cut_angle_mem_turn z z.2⟩

/-- Native diffeomorphism, with the genuine global branch on the
actual complement of the seam and both smooth maps checked. -/
def actualBookOpenTurnDiffeomorphism :
    Diffeomorph IR IC actualBookOpenTurn actualBookCircleCut ∞ := by
  refine ⟨⟨actualBookOpenTurnExp,actualBookOpenTurnInverse,?_,?_⟩,?_,?_⟩
  · intro t
    exact Subtype.ext (actual_book_cut_angle_exp t t.2)
  · intro z
    exact Subtype.ext (actual_book_exp_cut_angle z)
  · apply (ContMDiff.subtypeVal_comp_iff actualBookCircleCut actualBookOpenTurnExp).mp
    exact actual_book_circle_exp_smooth.comp contMDiff_subtype_val
  · apply (ContMDiff.subtypeVal_comp_iff actualBookOpenTurn actualBookOpenTurnInverse).mp
    intro z
    exact (actual_book_cut_angle_smooth_at z z.2).comp z contMDiff_subtype_val.contMDiffAt

#print axioms actual_book_circle_neg_mem_slitPlane
#print axioms actual_book_cut_angle_mem_turn
#print axioms actual_book_exp_cut_angle
#print axioms actual_book_cut_angle_exp
#print axioms actual_book_cut_angle_smooth_at
#print axioms actualBookOpenTurnDiffeomorphism
end CannasHarness.Smooth.Ch30BookCircle
