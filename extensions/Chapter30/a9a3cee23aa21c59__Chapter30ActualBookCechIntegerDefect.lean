import CannasHarness.Chapter30ActualBookCechCenteredLog
import CannasHarness.Chapter30ActualCechWeightedDescent

/-! The actual integer defect of lifted transition phases on
the native period-one circle. The period kernel, not a postulate,
forces integral locally constant coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IB" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Original transition phases and real continuous lifts on
each true double intersection. Cocycle signs use the
left-action order `phase j k * phase i j = phase i k`. -/
structure BookCechSmoothCircleLifts (U : ι→Set B) where
  phase : ι→ι→B→Circle
  phaseSmooth : ∀ i j,ContMDiffOn IB IC ∞ (phase i j) (U i ∩ U j)
  phaseCocycle : ∀ i j k x,x∈U i → x∈U j → x∈U k →
    phase j k x * phase i j x=phase i k x
  logs : ι→ι→B→ℝ
  logContinuous : ∀ i j,ContinuousOn (logs i j) (U i ∩ U j)
  lift : ∀ i j x,x∈U i → x∈U j → actualBookCircleExp (logs i j x)=phase i j x

variable {U : ι→Set B}

theorem BookCechSmoothCircleLifts.logsSmooth (a : BookCechSmoothCircleLifts (E:=E) U)
    (hU : ∀ i,IsOpen (U i)) (i j : ι) :
    ContMDiffOn IB IR ∞ (a.logs i j) (U i ∩ U j) :=
  book_continuous_period_one_lift_smoothOn _ _ _ ((hU i).inter (hU j))
    (a.phaseSmooth i j) (a.logContinuous i j) (fun x hx => a.lift i j x hx.1 hx.2)

theorem BookCechSmoothCircleLifts.existsIntDefect (a : BookCechSmoothCircleLifts (E:=E) U)
    (i j k : ι) (x : B) (hi : x∈U i) (hj : x∈U j) (hk : x∈U k) :
    ∃ z : ℤ,bookCechDeltaOne a.logs i j k x=(z:ℝ) := by
  apply (actual_book_circle_exp_eq_one_iff _).mp
  have he : bookCechDeltaOne a.logs i j k x+a.logs i k x=a.logs j k x+a.logs i j x := by
    unfold bookCechDeltaOne
    abel
  have hprod : actualBookCircleExp (bookCechDeltaOne a.logs i j k x) *
      actualBookCircleExp (a.logs i k x) = 1 * actualBookCircleExp (a.logs i k x) := by
    rw [←actual_book_circle_exp_add,he,actual_book_circle_exp_add,
      a.lift j k x hj hk,a.lift i j x hi hj,a.phaseCocycle i j k x hi hj hk,
      one_mul,a.lift i k x hi hk]
  exact mul_right_cancel hprod

def BookCechSmoothCircleLifts.intDefect (a : BookCechSmoothCircleLifts (E:=E) U)
    (i j k : ι) (x : B) : ℤ := by
  classical
  exact if h : x∈U i ∩ U j ∩ U k then
    Classical.choose (a.existsIntDefect i j k x h.1.1 h.1.2 h.2) else 0

theorem BookCechSmoothCircleLifts.intDefect_cast (a : BookCechSmoothCircleLifts (E:=E) U)
    (i j k : ι) (x : B) (hi : x∈U i) (hj : x∈U j) (hk : x∈U k) :
    (a.intDefect i j k x:ℝ)=bookCechDeltaOne a.logs i j k x := by
  classical
  unfold BookCechSmoothCircleLifts.intDefect
  rw [dif_pos (show x∈U i ∩ U j ∩ U k from ⟨⟨hi,hj⟩,hk⟩)]
  exact (Classical.choose_spec (a.existsIntDefect i j k x hi hj hk)).symm

theorem BookCechSmoothCircleLifts.intDefect_local_constant
    (a : BookCechSmoothCircleLifts (E:=E) U) (hU : ∀ i,IsOpen (U i))
    (i j k : ι) (x : B) (hi : x∈U i) (hj : x∈U j) (hk : x∈U k) :
    a.intDefect i j k =ᶠ[𝓝 x] fun _ => a.intDefect i j k x := by
  let W := U i ∩ U j ∩ U k
  let d := bookCechDeltaOne a.logs i j k
  have hW : IsOpen W := ((hU i).inter (hU j)).inter (hU k)
  have hx : x∈W := ⟨⟨hi,hj⟩,hk⟩
  have hc : ContinuousOn d W := by
    change ContinuousOn (a.logs j k - a.logs i k + a.logs i j) W
    exact (((a.logContinuous j k).mono fun _ hy => ⟨hy.1.2,hy.2⟩).sub
      ((a.logContinuous i k).mono fun _ hy => ⟨hy.1.1,hy.2⟩)).add
      ((a.logContinuous i j).mono inter_subset_left)
  have ha : ContinuousAt (fun y => |d y-d x|) x :=
    ((hc.continuousAt (hW.mem_nhds hx)).sub continuousAt_const).abs
  have hN : ∀ᶠ y in 𝓝 x, |d y-d x|<1 := by
    have hM : |d x-d x| ∈ Iio (1:ℝ) := by
      change |d x-d x|<1
      simp
    exact ha.preimage_mem_nhds (isOpen_Iio.mem_nhds hM)
  filter_upwards [hN,hW.mem_nhds hx] with y hy hyW
  change |bookCechDeltaOne a.logs i j k y-bookCechDeltaOne a.logs i j k x|<1 at hy
  rw [←a.intDefect_cast i j k y hyW.1.1 hyW.1.2 hyW.2,←a.intDefect_cast i j k x hi hj hk] at hy
  have hL := (abs_lt.mp hy).1
  have hR := (abs_lt.mp hy).2
  have hL' : -1<a.intDefect i j k y-a.intDefect i j k x := by exact_mod_cast hL
  have hR' : a.intDefect i j k y-a.intDefect i j k x<1 := by exact_mod_cast hR
  omega

theorem BookCechSmoothCircleLifts.intDefect_cocycle (a : BookCechSmoothCircleLifts (E:=E) U)
    (i j k l : ι) (x : B) (hi : x∈U i) (hj : x∈U j) (hk : x∈U k) (hl : x∈U l) :
    a.intDefect j k l x-a.intDefect i k l x+a.intDefect i j l x-a.intDefect i j k x=0 := by
  have h : (a.intDefect j k l x:ℝ)-(a.intDefect i k l x:ℝ)+(a.intDefect i j l x:ℝ)-
      (a.intDefect i j k x:ℝ)=0 := by
    rw [a.intDefect_cast j k l x hj hk hl,a.intDefect_cast i k l x hi hk hl,
      a.intDefect_cast i j l x hi hj hl,a.intDefect_cast i j k x hi hj hk]
    unfold bookCechDeltaOne
    abel
  exact_mod_cast h

def BookCechSmoothCircleLifts.realCocycle
    (a : BookCechSmoothCircleLifts (E:=E) U) (hU : ∀ i,IsOpen (U i)) :
    BookNativeCechRealTwo U where
  coeff := fun i j k x => (a.intDefect i j k x:ℝ)
  cocycle i j k l x hi hj hk hl := by
    change (a.intDefect j k l x:ℝ)-(a.intDefect i k l x:ℝ)+(a.intDefect i j l x:ℝ)-
      (a.intDefect i j k x:ℝ)=0
    exact_mod_cast a.intDefect_cocycle i j k l x hi hj hk hl
  local_constant i j k x hi hj hk :=
    (a.intDefect_local_constant hU i j k x hi hj hk).mono fun y hy => congrArg (fun z : ℤ => (z:ℝ)) hy

#print axioms BookCechSmoothCircleLifts.logsSmooth
#print axioms BookCechSmoothCircleLifts.intDefect_cast
#print axioms BookCechSmoothCircleLifts.intDefect_local_constant
#print axioms BookCechSmoothCircleLifts.intDefect_cocycle
#print axioms BookCechSmoothCircleLifts.realCocycle
end CannasHarness.Smooth.Ch30NativeChern
