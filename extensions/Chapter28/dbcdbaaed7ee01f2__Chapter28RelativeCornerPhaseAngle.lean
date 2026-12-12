import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Circle
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace CannasHarness.Chapter28RelativeCornerPhaseAngle

/-- Native real smoothness of the actual argument on the usual slit
plane, from the imaginary part of the genuine complex logarithm. -/
theorem arg_contDiffOn_slitPlane_real : ContDiffOn ℝ ∞ Complex.arg Complex.slitPlane := by
  intro z hz
  have h : ContDiffAt ℝ ∞ Complex.log z := (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have h' := (Complex.imCLM.contDiff.contDiffAt.comp z h).contDiffWithinAt (s:=Complex.slitPlane)
  have he : ((Complex.imCLM : ℂ → ℝ) ∘ Complex.log)=Complex.arg :=
    funext (fun x ↦ Complex.log_im x)
  rw [he] at h'
  exact h'

variable {ι E : Type}

/-- Actual phase relative to one anchor, with no independent branch
choice per point. -/
def cornerPhaseRatio (a : E→ι→ℂ) (c q : E) (i : ι) : ℂ := (a c i)⁻¹*a q i

/-- Actual angle with the book's period-one normalization. -/
def cornerPeriodOneLift (a : E→ι→ℂ) (c q : E) (i : ι) : ℝ :=
  Complex.arg (cornerPhaseRatio a c q i)/(2*Real.pi)

theorem cornerPhaseRatio_self (a : E→ι→ℂ) (c : E) (i : ι) (h : a c i≠0) :
    cornerPhaseRatio a c c i=1 := inv_mul_cancel₀ h

theorem cornerPeriodOneLift_self (a : E→ι→ℂ) (c : E) (h : ∀i,a c i≠0) :
    cornerPeriodOneLift a c c=0 := by
  funext i
  change Complex.arg (cornerPhaseRatio a c c i)/(2*Real.pi)=0
  rw [cornerPhaseRatio_self a c i (h i),Complex.arg_one,zero_div]

theorem two_pi_cornerPeriodOneLift (a : E→ι→ℂ) (c q : E) (i : ι) :
    2*Real.pi*cornerPeriodOneLift a c q i=Complex.arg (cornerPhaseRatio a c q i) := by
  unfold cornerPeriodOneLift
  have h : 2*Real.pi≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  field_simp

/-- Exact recovery via the actual period-one Circle exponential,
with anchor multiplied in the original torus coordinate. -/
theorem cornerPeriodOneLift_reconstruct (a : E→ι→ℂ) (c q : E) (i : ι)
    (hc : ‖a c i‖=1) (hq : ‖a q i‖=1) :
    a c i * (Circle.exp (2*Real.pi*cornerPeriodOneLift a c q i) : ℂ)=a q i := by
  have hC : a c i≠0 := by
    intro h;rw [h,norm_zero] at hc;exact zero_ne_one hc
  have hR : ‖cornerPhaseRatio a c q i‖=1 := by
    rw [cornerPhaseRatio,norm_mul,norm_inv,hc,hq,inv_one,one_mul]
  have hE : Complex.exp (Complex.arg (cornerPhaseRatio a c q i)*Complex.I)=cornerPhaseRatio a c q i := by
    simpa only [hR,Complex.ofReal_one,one_mul] using
      Complex.norm_mul_exp_arg_mul_I (cornerPhaseRatio a c q i)
  rw [Circle.coe_exp,two_pi_cornerPeriodOneLift,hE,cornerPhaseRatio,←mul_assoc,
    mul_inv_cancel₀ hC,one_mul]

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : E → (ι→ℂ)) (D : Set E) (c : E)
  (hA : ContDiffOn ℝ ∞ a D) (hC : c∈D) (hN : ∀q∈D,∀i : ι,‖a q i‖=1)

include hA hC hN in
/-- A relative ball in the actual parameter set works at all walls:
simultaneous right-half-plane normalization follows from genuine
within-continuity, not a smooth open extension of a. -/
theorem cornerPhaseRatio_exists_repositive_relative_ball :
    ∃ e : ℝ,0<e ∧ ∀q∈Metric.ball c e ∩ D,∀i,0<(cornerPhaseRatio a c q i).re := by
  have hO : IsOpen {z : ℂ | 0<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h (i : ι) : ∀ᶠ q in 𝓝[D] c,0<(cornerPhaseRatio a c q i).re := by
    have h0 := hN c hC i
    have hne : a c i≠0 := by intro h';rw [h',norm_zero] at h0;exact zero_ne_one h0
    have hc : ContinuousWithinAt (fun q ↦ cornerPhaseRatio a c q i) D c :=
      continuousWithinAt_const.mul (((contDiffOn_pi.mp hA i).continuousOn) c hC)
    have hn : cornerPhaseRatio a c c i∈({z : ℂ|0<z.re} : Set ℂ) := by
      rw [cornerPhaseRatio_self a c i hne]
      change (0:ℝ)<1
      exact zero_lt_one
    exact hc (hO.mem_nhds hn)
  have H : {q : E|∀i,0<(cornerPhaseRatio a c q i).re}∈𝓝[D] c :=
    eventually_all.mpr h
  exact Metric.mem_nhdsWithin_iff.mp H

include hA in
theorem cornerPeriodOneLift_smoothOn (U : Set E) (hUD : U⊆D)
    (hPos : ∀q∈U,∀i,0<(cornerPhaseRatio a c q i).re) :
    ContDiffOn ℝ ∞ (cornerPeriodOneLift a c) U := by
  apply contDiffOn_pi.mpr
  intro i
  have hR : ContDiffOn ℝ ∞ (fun q ↦ cornerPhaseRatio a c q i) U :=
    contDiffOn_const.mul ((contDiffOn_pi.mp hA i).mono hUD)
  have hM : MapsTo (fun q ↦ cornerPhaseRatio a c q i) U Complex.slitPlane :=
    fun q hq ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hPos q hq i))
  exact (arg_contDiffOn_slitPlane_real.comp hR hM).div_const _

include hA hC hN in
/-- Construct a single actual joint smooth period-one lift on a
relative neighborhood, centered at zero, including any corner anchor. -/
theorem actualCornerPeriodOneLift_exists :
    ∃ e : ℝ,0<e ∧ ContDiffOn ℝ ∞ (cornerPeriodOneLift a c) (Metric.ball c e∩D) ∧
      cornerPeriodOneLift a c c=0 ∧
      ∀q∈Metric.ball c e∩D,∀i,
        a c i*(Circle.exp (2*Real.pi*cornerPeriodOneLift a c q i):ℂ)=a q i := by
  obtain ⟨e,he,hE⟩ := cornerPhaseRatio_exists_repositive_relative_ball a D c hA hC hN
  refine ⟨e,he,cornerPeriodOneLift_smoothOn a D c hA _ inter_subset_right hE,?_,?_⟩
  · apply cornerPeriodOneLift_self
    intro i hi
    have h := hN c hC i
    rw [hi,norm_zero] at h
    exact zero_ne_one h
  · intro q hq i
    exact cornerPeriodOneLift_reconstruct a c q i (hN c hC i) (hN q hq.2 i)
end CannasHarness.Chapter28RelativeCornerPhaseAngle
