import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An actual smooth real clock that equals the ORIGINAL time on the
entire closed [0,1], not a flattening or other reparameterization there.
Its range lies in any given open collar of [0,1]. This globalization is
conditional on an actual smooth family on that collar; it does not
pretend to extend input supplied only on [0,1]. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualOriginalTimeClock

def collarClockLeft (ε t : ℝ) : ℝ := t*Real.smoothTransition ((t+ε)/ε)
def collarClockRight (ε t : ℝ) : ℝ := 1+(t-1)*Real.smoothTransition ((1+ε-t)/ε)
def originalTimeClock (ε : ℝ) : ℝ→ℝ := collarClockRight ε ∘ collarClockLeft ε

theorem collarClockLeft_eq (ε : ℝ) (hε : 0<ε) {t : ℝ} (ht : 0≤t) :
    collarClockLeft ε t=t := by
  have hq : 1≤(t+ε)/ε := (le_div_iff₀ hε).2 (by linarith)
  rw [collarClockLeft,Real.smoothTransition.one_of_one_le hq,mul_one]

theorem collarClockRight_eq (ε : ℝ) (hε : 0<ε) {t : ℝ} (ht : t≤1) :
    collarClockRight ε t=t := by
  have hq : 1≤(1+ε-t)/ε := (le_div_iff₀ hε).2 (by linarith)
  rw [collarClockRight,Real.smoothTransition.one_of_one_le hq,mul_one]
  ring

theorem collarClockLeft_gt_neg (ε : ℝ) (hε : 0<ε) (t : ℝ) :
    -ε<collarClockLeft ε t := by
  by_cases hlow : t≤ -ε
  · have hq : (t+ε)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [collarClockLeft,Real.smoothTransition.zero_of_nonpos hq,mul_zero]
    exact neg_lt_zero.mpr hε
  · have ht : -ε<t := lt_of_not_ge hlow
    by_cases hn : t≤0
    · apply ht.trans_le
      simpa only [mul_one,collarClockLeft] using
        mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one ((t+ε)/ε)) hn
    · rw [collarClockLeft_eq ε hε (le_of_lt (lt_of_not_ge hn))]
      exact ht

theorem collarClockRight_lt_top (ε : ℝ) (hε : 0<ε) (t : ℝ) :
    collarClockRight ε t<1+ε := by
  by_cases htop : 1+ε≤t
  · have hq : (1+ε-t)/ε≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    rw [collarClockRight,Real.smoothTransition.zero_of_nonpos hq,mul_zero,add_zero]
    linarith
  · have ht : t<1+ε := lt_of_not_ge htop
    by_cases hn : t≤1
    · rwa [collarClockRight_eq ε hε hn]
    · have hb : (t-1)*Real.smoothTransition ((1+ε-t)/ε)≤(t-1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.smoothTransition.le_one ((1+ε-t)/ε)) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hn)))
      unfold collarClockRight
      linarith

theorem originalTimeClock_mem_collar (ε : ℝ) (hε : 0<ε) (t : ℝ) :
    originalTimeClock ε t∈Ioo (-ε) (1+ε) := by
  let a := collarClockLeft ε t
  change (-ε<collarClockRight ε a) ∧ collarClockRight ε a<1+ε
  refine ⟨?_,collarClockRight_lt_top ε hε a⟩
  by_cases ha : a≤1
  · rw [collarClockRight_eq ε hε ha]
    exact collarClockLeft_gt_neg ε hε t
  · have h := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ha)))
      (Real.smoothTransition.nonneg ((1+ε-a)/ε))
    unfold collarClockRight
    linarith

theorem originalTimeClock_eq_original (ε : ℝ) (hε : 0<ε) {t : ℝ} (h : t∈timeInterval) :
    originalTimeClock ε t=t := by
  change collarClockRight ε (collarClockLeft ε t)=t
  rw [collarClockLeft_eq ε hε h.1,collarClockRight_eq ε hε h.2]

theorem originalTimeClock_smooth (ε : ℝ) : ContDiff ℝ ∞ (originalTimeClock ε) := by
  have hL : ContDiff ℝ ∞ (collarClockLeft ε) := by
    unfold collarClockLeft
    exact contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const ε))
  have hR : ContDiff ℝ ∞ (collarClockRight ε) := by
    unfold collarClockRight
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)))
  exact hR.comp hL

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] {k : ℕ}

/-- A genuine collar-smooth family can be made globally smooth in time
without changing a single value at any original t∈[0,1]. -/
theorem originalTimeClock_smoothFamily_from_collar (ε : ℝ) (hε : 0<ε)
    (w : ℝ→Form F M k) (hw : Form.IsSmoothFamily w (Ioo (-ε) (1+ε))) :
    Form.IsSmoothFamily (w ∘ originalTimeClock ε) univ ∧ EqOn (w ∘ originalTimeClock ε) w timeInterval := by
  constructor
  · intro p
    let A : ℝ×F→ℝ×F := fun z=>(originalTimeClock ε z.1,z.2)
    have hA : ContDiff ℝ ∞ A := ((originalTimeClock_smooth ε).comp contDiff_fst).prodMk contDiff_snd
    exact (hw p).comp hA.contDiffOn (fun z hz=>⟨originalTimeClock_mem_collar ε hε z.1,hz.2⟩)
  · intro t ht
    exact congrArg w (originalTimeClock_eq_original ε hε ht)

#print axioms originalTimeClock_mem_collar
#print axioms originalTimeClock_eq_original
#print axioms originalTimeClock_smooth
#print axioms originalTimeClock_smoothFamily_from_collar
end CannasHarness.Smooth.Ch07ActualOriginalTimeClock
