import CannasHarness.Chapter30ActualBookLocalPhaseLog
import CannasHarness.Chapter30ActualBookCechCenteredLog
import CannasHarness.Chapter30ActualCechPatchDifferentialAlgebra

/-! The differential of a genuine period-one phase on its
original open domain. Local logarithms differ by an actual
locally constant integer, so their ordinary native one-forms
agree, with no global angle or extension assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

structure BookNativeSmoothPhaseLogAt (U : Set P) (q : P→Circle) (x : P) where
  patch : Set P
  isOpen_patch : IsOpen patch
  mem_patch : x∈patch
  subset_domain : patch⊆U
  log : P→ℝ
  smooth : ContMDiffOn IP IR ∞ log patch
  exponent : EqOn (actualBookCircleExp ∘ log) q patch

def bookNativeSmoothPhaseLogAt (U : Set P) (hU : IsOpen U)
    (q : P→Circle) (hq : ContMDiffOn IP IC ∞ q U) (x : P) (hx : x∈U) :
    BookNativeSmoothPhaseLogAt (F:=F) U q x := by
  classical
  apply Classical.choice
  obtain ⟨V,hV,hxV,hVU,f,hf,hlog⟩ := book_native_phase_exists_local_log U hU q hq.continuousOn x hx
  exact ⟨⟨V,hV,hxV,hVU,f,book_continuous_period_one_lift_smoothOn q f V hV (hq.mono hVU) hf hlog,hlog⟩⟩

variable [IsManifold 𝓘(ℝ,F) ∞ P]

theorem book_native_equal_phase_log_differentials (U : Set P) (hU : IsOpen U)
    (f g : P→ℝ) (hf : ContMDiffOn IP IR ∞ f U) (hg : ContMDiffOn IP IR ∞ g U)
    (h : EqOn (actualBookCircleExp ∘ f) (actualBookCircleExp ∘ g) U) (x : P) (hx : x∈U) :
    bookNativeCechDifferential (E:=F) f x=bookNativeCechDifferential (E:=F) g x := by
  let d : P→ℝ := f-g
  have hk : ∀ y∈U,actualBookCircleExp (d y)=1 := by
    intro y hy
    have hmul : actualBookCircleExp (d y)*actualBookCircleExp (g y)=actualBookCircleExp (g y) := by
      change actualBookCircleExp (f y-g y)*actualBookCircleExp (g y)=_
      rw [←actual_book_circle_exp_add,sub_add_cancel]
      exact h hy
    exact mul_right_cancel (hmul.trans (one_mul _).symm)
  obtain ⟨j,hj,hjloc⟩ := book_native_period_kernel_locally_constant_integer
    U hU d (hf.continuousOn.sub hg.continuousOn) hk
  have hloc : d =ᶠ[𝓝 x] fun _=>d x := by
    filter_upwards [hU.mem_nhds hx,hjloc x hx] with y hy hxy
    exact (hj y hy).symm.trans (by rw [hxy,hj x hx])
  exact sub_eq_zero.mp
    ((book_native_cech_differential_sub_at f g U hU hf hg x hx).symm.trans
      (book_native_cech_differential_of_local_constant d x hloc))

omit [IsManifold 𝓘(ℝ,F) ∞ P] in
def bookNativePeriodOnePhaseDifferential (U : Set P) (hU : IsOpen U)
    (q : P→Circle) (hq : ContMDiffOn IP IC ∞ q U) : Form F P 1 :=
  fun x=>by
    classical
    exact if hx : x∈U then bookNativeCechDifferential (E:=F)
      (bookNativeSmoothPhaseLogAt U hU q hq x hx).log x else 0

theorem book_native_period_one_phase_differential_eq_log
    (U : Set P) (hU : IsOpen U) (q : P→Circle) (hq : ContMDiffOn IP IC ∞ q U)
    (V : Set P) (hV : IsOpen V) (hVU : V⊆U) (f : P→ℝ)
    (hf : ContMDiffOn IP IR ∞ f V) (hlog : EqOn (actualBookCircleExp ∘ f) q V)
    (x : P) (hx : x∈V) :
    bookNativePeriodOnePhaseDifferential U hU q hq x=bookNativeCechDifferential (E:=F) f x := by
  classical
  have hxU := hVU hx
  let L := bookNativeSmoothPhaseLogAt U hU q hq x hxU
  unfold bookNativePeriodOnePhaseDifferential
  rw [dif_pos hxU]
  change bookNativeCechDifferential (E:=F) L.log x=_
  exact book_native_equal_phase_log_differentials (L.patch∩V) (L.isOpen_patch.inter hV)
    L.log f (L.smooth.mono inter_subset_left) (hf.mono inter_subset_right)
    (fun _ hy=>(L.exponent hy.1).trans (hlog hy.2).symm) x ⟨L.mem_patch,hx⟩

theorem book_native_period_one_phase_differential_eval_log
    (U : Set P) (hU : IsOpen U) (q : P→Circle) (hq : ContMDiffOn IP IC ∞ q U)
    (V : Set P) (hV : IsOpen V) (hVU : V⊆U) (f : P→ℝ)
    (hf : ContMDiffOn IP IR ∞ f V) (hlog : EqOn (actualBookCircleExp ∘ f) q V)
    (x : P) (hx : x∈V) (v : F) :
    Form.eval₁ (bookNativePeriodOnePhaseDifferential U hU q hq) x v=
      (show F→L[ℝ]ℝ from mfderiv IP IR f x) v := by
  change bookNativePeriodOnePhaseDifferential U hU q hq x ![v]=_
  rw [book_native_period_one_phase_differential_eq_log U hU q hq V hV hVU f hf hlog x hx]
  exact book_native_cech_differential_eval f x (hf.contMDiffAt (hV.mem_nhds hx)) v

variable [FiniteDimensional ℝ F] [T2Space P] [CompactSpace P]

theorem book_native_period_one_phase_differential_smoothOn
    (U : Set P) (hU : IsOpen U) (q : P→Circle) (hq : ContMDiffOn IP IC ∞ q U) :
    (bookNativePeriodOnePhaseDifferential U hU q hq).IsSmoothOn U := by
  intro b y hy
  let c := chartAt F b
  let x := c.symm y
  have hx : x∈U := hy.2
  let L := bookNativeSmoothPhaseLogAt U hU q hq x hx
  let A := bookNativePeriodOnePhaseDifferential U hU q hq
  let D := bookNativeCechDifferential (E:=F) L.log
  have he : bookNativeFormView A =ᶠ[𝓝 x] bookNativeFormView D :=
    Filter.eventuallyEq_of_mem (L.isOpen_patch.mem_nhds L.mem_patch)
      (fun z hz=>book_native_period_one_phase_differential_eq_log U hU q hq L.patch L.isOpen_patch
        L.subset_domain L.log L.smooth L.exponent z hz)
  have hec := book_native_cech_inChart_eventuallyEq A D b y hy.1 he
  have hV : IsOpen (c.target∩c.symm⁻¹' L.patch) := c.symm.isOpen_inter_preimage L.isOpen_patch
  have hDc : ContDiffAt ℝ ∞ (Form.inChart D b) y :=
    ((book_native_cech_differential_smoothOn L.patch L.isOpen_patch L.log L.smooth) b).contDiffAt
      (hV.mem_nhds ⟨hy.1,L.mem_patch⟩)
  exact (hDc.congr_of_eventuallyEq hec).contDiffWithinAt

theorem book_native_period_one_phase_differential_closedOn
    (U : Set P) (hU : IsOpen U) (q : P→Circle) (hq : ContMDiffOn IP IC ∞ q U)
    (x : P) (hx : x∈U) :
    Form.exteriorDerivative (bookNativePeriodOnePhaseDifferential U hU q hq) x=0 := by
  let L := bookNativeSmoothPhaseLogAt U hU q hq x hx
  exact (book_native_cech_patch_exterior_congr_at _ _ L.patch L.isOpen_patch
      (fun z hz=>book_native_period_one_phase_differential_eq_log U hU q hq L.patch L.isOpen_patch
        L.subset_domain L.log L.smooth L.exponent z hz) x L.mem_patch).trans
    (book_native_cech_exterior_differential_zero L.patch L.isOpen_patch L.log L.smooth x L.mem_patch)

#print axioms bookNativeSmoothPhaseLogAt
#print axioms book_native_equal_phase_log_differentials
#print axioms book_native_period_one_phase_differential_eq_log
#print axioms book_native_period_one_phase_differential_eval_log
#print axioms book_native_period_one_phase_differential_smoothOn
#print axioms book_native_period_one_phase_differential_closedOn
end CannasHarness.Smooth.Ch30NativeChern
