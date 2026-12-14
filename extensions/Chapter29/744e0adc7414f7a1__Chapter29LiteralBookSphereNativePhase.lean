import CannasHarness.Chapter29LiteralBookSpherePhaseClock
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock

def phaseChartShift (k : Bool) : ℝ := if k then 1/2 else 0

def phaseChartSign (k : Bool) : ℂ := if k then -1 else 1

theorem phaseChartSign_eq_clock (k : Bool) : phaseChartSign k = P (phaseChartShift k) := by
  cases k
  · exact (bookSpherePoleCharacter_zero false).symm
  · exact phaseClock_half.symm

def phaseChartTurn (k : Bool) (u : BookUnitPhase) : BookUnitPhase :=
  bookPhasePoint (phaseChartSign k * u.val) (by
    cases k <;> simp [phaseChartSign,bookPhase_norm u])

theorem phaseChartTurn_continuous (k : Bool) : Continuous (phaseChartTurn k) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

@[simp] theorem phaseChartTurn_turn (k : Bool) (u : BookUnitPhase) :
    phaseChartTurn k (phaseChartTurn k u) = u := by
  apply Subtype.ext
  change phaseChartSign k * (phaseChartSign k * u.val) = u.val
  cases k <;> simp [phaseChartSign]

def phaseChartParameter (k : Bool) (t : ℝ) : BookUnitPhase :=
  phaseChartTurn k (bookSpherePeriodPhase t)

theorem phaseChartParameter_coe (k : Bool) (t : ℝ) :
    (phaseChartParameter k t).val = P (t + phaseChartShift k) := by
  change phaseChartSign k * P t = _
  rw [phaseClock_add,phaseChartSign_eq_clock,mul_comm]

theorem phaseChartParameter_contDiff (k : Bool) :
    ContDiff ℝ ∞ (fun t : ℝ => (phaseChartParameter k t).val) := by
  change ContDiff ℝ ∞ (fun t : ℝ => phaseChartSign k * bookSpherePoleCharacter false t)
  exact contDiff_const.mul (bookSpherePoleCharacter_contDiff false)

/-- The genuine unit circle charts for the period-one clock, cutting
the given geometric circle at the two alternate phases. -/
def bookPhaseClockChart (k : Bool) : OpenPartialHomeomorph BookUnitPhase ℝ where
  toFun := phaseClockReadout ∘ phaseChartTurn k
  invFun := phaseChartParameter k
  source := {u | (phaseChartTurn k u).val ≠ -1}
  target := Ioo (-(1/2 : ℝ)) (1/2)
  map_source' := fun u hu => phaseClockReadout_mem_open (phaseChartTurn k u) hu
  map_target' t ht := by
    change (phaseChartTurn k (phaseChartTurn k (bookSpherePeriodPhase t))).val ≠ -1
    rw [phaseChartTurn_turn]
    exact phaseClock_open_ne_cut t ht
  left_inv' u _ := by
    change phaseChartTurn k
        (bookSpherePeriodPhase (phaseClockReadout (phaseChartTurn k u))) = u
    have h : bookSpherePeriodPhase (phaseClockReadout (phaseChartTurn k u)) = phaseChartTurn k u :=
      Subtype.ext (phaseClockReadout_exact (phaseChartTurn k u))
    rw [h,phaseChartTurn_turn]
  right_inv' t ht := by
    change phaseClockReadout (phaseChartTurn k (phaseChartTurn k (bookSpherePeriodPhase t))) = t
    rw [phaseChartTurn_turn]
    exact phaseClockReadout_inverse t ht
  open_source := isOpen_ne_fun
    (continuous_subtype_val.comp (phaseChartTurn_continuous k)) continuous_const
  open_target := isOpen_Ioo
  continuousOn_toFun u hu :=
    ((phaseClockReadout_continuousAt (phaseChartTurn k u) hu).comp
      (phaseChartTurn_continuous k).continuousAt).continuousWithinAt
  continuousOn_invFun :=
    ((phaseChartParameter_contDiff k).continuous.subtype_mk _).continuousOn

theorem bookPhaseClockChart_symm (k : Bool) :
    (bookPhaseClockChart k).symm = phaseChartParameter k := rfl

theorem bookPhaseClockChart_cover (u : BookUnitPhase) :
    u ∈ (bookPhaseClockChart false).source ∨ u ∈ (bookPhaseClockChart true).source := by
  change (phaseChartSign false * u.val ≠ -1) ∨ (phaseChartSign true * u.val ≠ -1)
  simp only [phaseChartSign,Bool.false_eq_true,if_false,if_true,one_mul,neg_mul]
  by_cases hu : u.val = -1
  · right
    rw [hu]
    norm_num
  · exact Or.inl hu

/-- Actual overlap representatives differ by an integral clock period
after reading out their fixed chart shifts. -/
theorem phaseClockTransition_int (a b : Bool) (x : ℝ)
    (hx : x ∈ ((bookPhaseClockChart a).symm.trans (bookPhaseClockChart b)).source) :
    ∃ m : ℤ, ((bookPhaseClockChart a).symm.trans (bookPhaseClockChart b)) x +
        phaseChartShift b = x + phaseChartShift a + (m : ℝ) := by
  have h := hx
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at h
  have hh := (bookPhaseClockChart b).left_inv h.2
  change phaseChartParameter b ((bookPhaseClockChart b) ((bookPhaseClockChart a).symm x)) =
    phaseChartParameter a x at hh
  have hc := congrArg Subtype.val hh
  rw [phaseChartParameter_coe,phaseChartParameter_coe] at hc
  exact (phaseClock_eq_iff_int _ _).mp hc

/-- Genuine smooth changes of coordinates on the actual branch domains.
The integer shift is locally constant, even when two branches meet. -/
theorem phaseClockTransition_smooth (a b : Bool) :
    ContDiffOn ℝ ∞ ((bookPhaseClockChart a).symm.trans (bookPhaseClockChart b))
      ((bookPhaseClockChart a).symm.trans (bookPhaseClockChart b)).source := by
  let e := (bookPhaseClockChart a).symm.trans (bookPhaseClockChart b)
  intro x hx
  change ContDiffWithinAt ℝ ∞ (e : ℝ → ℝ) e.source x
  have hg : ContinuousAt (fun y : ℝ => e y - y) x :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).sub continuousAt_id
  have hh : ContinuousAt (fun y : ℝ => |(e y - y) - (e x - x)|) x :=
    (hg.sub continuousAt_const).abs
  have hsmall : ∀ᶠ y in 𝓝 x, |(e y-y)-(e x-x)| < 1 :=
    hh.tendsto.eventually (gt_mem_nhds (by simp : |(e x-x)-(e x-x)| < 1))
  obtain ⟨m, hm⟩ := phaseClockTransition_int a b x hx
  have hloc : (e : ℝ → ℝ) =ᶠ[𝓝 x] fun y => y + (e x - x) := by
    filter_upwards [e.open_source.mem_nhds hx,hsmall] with y hy hyclose
    obtain ⟨n, hn⟩ := phaseClockTransition_int a b y hy
    change e x + phaseChartShift b = x + phaseChartShift a + (m : ℝ) at hm
    change e y + phaseChartShift b = y + phaseChartShift a + (n : ℝ) at hn
    have hlo : (-1 : ℝ) < (n : ℝ) - (m : ℝ) := by linarith [(abs_lt.mp hyclose).1]
    have hhi : (n : ℝ) - (m : ℝ) < 1 := by linarith [(abs_lt.mp hyclose).2]
    have hli : (-1 : ℤ) < n-m := by exact_mod_cast hlo
    have hui : n-m < (1 : ℤ) := by exact_mod_cast hhi
    have he : n = m := by omega
    rw [he] at hn
    linarith
  exact (contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hloc |>.contDiffWithinAt

@[implicit_reducible]
def bookNativeUnitPhaseChartedSpace : ChartedSpace ℝ BookUnitPhase := by
  classical
  refine {
    atlas := {e | ∃ k : Bool, e = bookPhaseClockChart k}
    chartAt := fun u => if u ∈ (bookPhaseClockChart false).source
      then bookPhaseClockChart false else bookPhaseClockChart true
    mem_chart_source := ?_
    chart_mem_atlas := ?_
  }
  · intro u
    split_ifs with hu
    · exact hu
    · exact (bookPhaseClockChart_cover u).resolve_left hu
  · intro u
    split_ifs
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem bookNativeUnitPhase_isManifold :
    letI := bookNativeUnitPhaseChartedSpace
    IsManifold 𝓘(ℝ,ℝ) ∞ BookUnitPhase := by
  letI := bookNativeUnitPhaseChartedSpace
  apply isManifold_of_contDiffOn
  intro e f he hf
  change ∃ k : Bool, e = bookPhaseClockChart k at he
  change ∃ k : Bool, f = bookPhaseClockChart k at hf
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq]
    using phaseClockTransition_smooth a b

local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold 𝓘(ℝ,ℝ) ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

theorem bookPhaseClockChart_mem_atlas (k : Bool) :
    bookPhaseClockChart k ∈ atlas ℝ BookUnitPhase := ⟨k,rfl⟩

/-- The actual complex inclusion, smooth in the true normalized phase atlas. -/
theorem bookNativeUnitPhase_val_contMDiff :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (Subtype.val : BookUnitPhase → ℂ) := by
  intro u
  have ha : ∃ k : Bool, u ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover u with hu|hu
    · exact ⟨false,hu⟩
    · exact ⟨true,hu⟩
  obtain ⟨k,hu⟩ := ha
  have he := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,ℝ))
    (n := ∞) (bookPhaseClockChart_mem_atlas k)
  have hf := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,ℂ)) (n := ∞) u.val
  apply (contMDiffWithinAt_univ).mp
  refine (contMDiffWithinAt_iff_of_mem_maximalAtlas he hf hu (mem_chart_source ℂ u.val)).mpr
    ⟨continuous_subtype_val.continuousWithinAt,?_⟩
  change ContDiffWithinAt ℝ ∞ (fun t : ℝ => (phaseChartParameter k t).val) _ _
  exact (phaseChartParameter_contDiff k).contDiffAt.contDiffWithinAt

#print axioms phaseChartParameter_coe
#print axioms phaseChartParameter_contDiff
#print axioms bookPhaseClockChart
#print axioms bookPhaseClockChart_cover
#print axioms phaseClockTransition_int
#print axioms phaseClockTransition_smooth
#print axioms bookNativeUnitPhaseChartedSpace
#print axioms bookNativeUnitPhase_isManifold
#print axioms bookNativeUnitPhase_val_contMDiff
end CannasHarness.Chapter29LiteralBookSphereNativePhase

