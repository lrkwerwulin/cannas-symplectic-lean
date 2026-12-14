import CannasHarness.Chapter29LiteralBookSphereClockWedge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Filter Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereOriginalBandCharts
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph
open CannasHarness.Chapter29LiteralBookSphereBandClockJets
open CannasHarness.Chapter29LiteralBookSphereClockWedge

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "IE" => 𝓘(ℝ,ℝ×ℝ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold I₁ ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

private def heightChart : OpenPartialHomeomorph BookOpenHeight ℝ :=
  bookOpenHeights.openPartialHomeomorphSubtypeCoe ⟨⟨(0 : ℝ),by change (0 : ℝ) ∈ Ioo (-1 : ℝ) 1; norm_num [Set.mem_Ioo]⟩⟩

private theorem heightChart_target : heightChart.target = Ioo (-1 : ℝ) 1 :=
  TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target ..

/-- The actual phase-branch times height charts on the inherited
original sphere band. Different phase branches are not a global angle. -/
def bookOriginalBandChart (k : Bool) : OpenPartialHomeomorph BookOpenSphereBand (ℝ×ℝ) :=
  bookOpenSphereBandHomeomorph.symm.transOpenPartialHomeomorph ((bookPhaseClockChart k).prod heightChart)

theorem bookOriginalBandChart_target (k : Bool) :
    (bookOriginalBandChart k).target = (bookPhaseClockChart k).target ×ˢ Ioo (-1 : ℝ) 1 := by
  change (bookPhaseClockChart k).target ×ˢ heightChart.target = _
  rw [heightChart_target]

theorem bookOriginalBandChart_cover (p : BookOpenSphereBand) :
    ∃ k : Bool, p ∈ (bookOriginalBandChart k).source := by
  obtain ⟨k,hk⟩ : ∃ k : Bool, bookOpenBandPhase p ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover (bookOpenBandPhase p) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  exact ⟨k,hk,mem_univ _⟩

theorem bookOriginalBandChart_contMDiffOn (k : Bool) :
    ContMDiffOn I₂ IE ∞ (bookOriginalBandChart k) (bookOriginalBandChart k).source := by
  have h := IsManifold.subset_maximalAtlas (I := I₁) (n := ∞) (bookPhaseClockChart_mem_atlas k)
  have hθ : ContMDiffOn I₂ I₁ ∞ (fun p : BookOpenSphereBand =>
      bookPhaseClockChart k (bookOpenBandPhase p)) (bookOriginalBandChart k).source :=
    (contMDiffOn_of_mem_maximalAtlas h).comp bookOpenBandPhase_contMDiff.contMDiffOn
      (fun _ hp => hp.1)
  exact hθ.prodMk_space bookOpenBandPhysicalHeight_contMDiff.contMDiffOn

private def phaseShiftPair (k : Bool) (q : ℝ×ℝ) : ℝ×ℝ := (phaseChartShift k,0) + q

private theorem phaseShiftPair_eq (k : Bool) (q : ℝ×ℝ) :
    phaseShiftPair k q = (q.1+phaseChartShift k,q.2) := by
  apply Prod.ext
  · exact add_comm _ _
  · exact zero_add _

/-- The inverse is the literal smooth latitude map with the specified
branch shift, not an auxiliary model transported only abstractly. -/
theorem bookOriginalBandChart_inverse_clock (k : Bool) (q : ℝ×ℝ)
    (hq : q ∈ (bookOriginalBandChart k).target) :
    ((bookOriginalBandChart k).symm q).val = bookLiteralSphereClock (phaseShiftPair k q) := by
  have hy := hq
  rw [bookOriginalBandChart_target] at hy
  have hv : (heightChart.symm q.2 : BookOpenHeight).val = q.2 :=
    heightChart.right_inv (by rw [heightChart_target]; exact hy.2)
  have hH : heightChart.symm q.2 = (⟨q.2,hy.2⟩ : BookOpenHeight) := Subtype.ext hv
  have hP : (bookPhaseClockChart k).symm q.1 =
      bookSpherePeriodPhase (q.1+phaseChartShift k) := Subtype.ext (phaseChartParameter_coe k q.1)
  change (bookOpenBandLatitude ((bookPhaseClockChart k).symm q.1,heightChart.symm q.2)).val = _
  rw [hP,hH,phaseShiftPair_eq,bookLiteralSphereClock_original (q.1+phaseChartShift k,q.2) hy.2]
  rfl

private theorem actual_inv_local_clock (k : Bool) (q : ℝ×ℝ) (hq : q ∈ (bookOriginalBandChart k).target) :
    (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) =ᶠ[𝓝 q]
      (bookLiteralSphereClock ∘ phaseShiftPair k) := by
  filter_upwards [(bookOriginalBandChart k).open_target.mem_nhds hq] with y hy
  exact bookOriginalBandChart_inverse_clock k y hy

private theorem phaseShiftPair_contMDiff (k : Bool) :
    ContMDiff IE IE ∞ (phaseShiftPair k) :=
  (contDiff_const.add contDiff_id).contMDiff

private theorem actual_clockChart_height_mem (k : Bool) (q : ℝ×ℝ)
    (hq : q ∈ (bookOriginalBandChart k).target) :
    phaseShiftPair k q ∈ bookLiteralClockDomain := by
  rw [bookOriginalBandChart_target] at hq
  rw [phaseShiftPair_eq]
  exact hq.2

theorem bookOriginalBandChart_symm_contMDiffOn (k : Bool) :
    ContMDiffOn IE I₂ ∞ (bookOriginalBandChart k).symm (bookOriginalBandChart k).target := by
  intro q hq
  have hc : ContMDiffAt IE I₂ ∞ (bookLiteralSphereClock ∘ phaseShiftPair k) q :=
    (bookLiteralSphereClock_contMDiffAt _ (actual_clockChart_height_mem k q hq)).comp q
      (phaseShiftPair_contMDiff k).contMDiffAt
  have hi := hc.congr_of_eventuallyEq (actual_inv_local_clock k q hq)
  exact ((ContMDiffAt.subtypeVal_comp_iff bookSphereOpenBand (bookOriginalBandChart k).symm q).mp
    hi).contMDiffWithinAt

private theorem actual_inv_clock_jet (k : Bool) (q : ℝ×ℝ) (hq : q ∈ (bookOriginalBandChart k).target)
    (v : ℝ×ℝ) :
    mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q v =
      mfderiv IE I₂ bookLiteralSphereClock (phaseShiftPair k q) v := by
  let P := phaseShiftPair k
  have hp : HasMFDerivAt IE IE P q (ContinuousLinearMap.id ℝ (ℝ×ℝ)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) q).const_add (phaseChartShift k,0)).hasMFDerivAt
  have hd := (bookLiteralSphereClock_contMDiffAt _ (actual_clockChart_height_mem k q hq)).mdifferentiableAt
    (by simp)
  have hc := hd.comp q hp.mdifferentiableAt
  have hi : (mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q :
      (ℝ×ℝ) →L[ℝ] ℂ) = mfderiv IE I₂ (bookLiteralSphereClock ∘ P) q :=
    (hc.hasMFDerivAt.congr_of_eventuallyEq (actual_inv_local_clock k q hq)).mfderiv
  have hL : (mfderiv IE IE P q : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) = ContinuousLinearMap.id ℝ (ℝ×ℝ) :=
    hp.mfderiv
  calc
    _ = mfderiv IE I₂ (bookLiteralSphereClock ∘ P) q v :=
      congrArg (fun L : (ℝ×ℝ) →L[ℝ] ℂ => L v) hi
    _ = mfderiv IE I₂ bookLiteralSphereClock (P q) (mfderiv IE IE P q v) :=
      mfderiv_comp_apply (x := q) hd hp.mdifferentiableAt v
    _ = _ := congrArg (fun w : ℝ×ℝ => (mfderiv IE I₂ bookLiteralSphereClock (P q) w : ℂ))
      (congrArg (fun L : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) => L v) hL)

/-- Literal dθ∧dh in each genuine band chart. Here θ is the branch
of the period-one circle coordinate; this theorem posits no global
real-valued angle. The coefficient is +1 in these ordered variables. -/
theorem bookOriginalBandChart_pullback_dtheta_wedge_dh (k : Bool) (q : ℝ×ℝ)
    (hq : q ∈ (bookOriginalBandChart k).target) (v w : ℝ×ℝ) :
    bookSphereNativeAuthorArea ((bookOriginalBandChart k).symm q).val
       ![mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q v,
         mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q w] =
      v.1*w.2 - v.2*w.1 := by
  let A := fun (p : BookRoundSphere) (a b : ℂ) => bookSphereNativeAuthorArea p ![a,b]
  let p0 := ((bookOriginalBandChart k).symm q).val
  let p1 := bookLiteralSphereClock (phaseShiftPair k q)
  let X : (ℝ×ℝ) → ℂ := mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q
  let Y : (ℝ×ℝ) → ℂ := mfderiv IE I₂ bookLiteralSphereClock (phaseShiftPair k q)
  have hPoint : p0 = p1 := bookOriginalBandChart_inverse_clock k q hq
  have hv : X v = Y v := actual_inv_clock_jet k q hq v
  have hw : X w = Y w := actual_inv_clock_jet k q hq w
  have hPair : (p0,X v,X w) = (p1,Y v,Y w) := Prod.ext hPoint (Prod.ext hv hw)
  have hA := congrArg (fun p : BookRoundSphere × ℂ × ℂ => A p.1 p.2.1 p.2.2) hPair
  exact hA.trans (bookLiteralSphereClock_pullback_dtheta_wedge_dh _
    (actual_clockChart_height_mem k q hq) v w)

#print axioms bookOriginalBandChart
#print axioms bookOriginalBandChart_target
#print axioms bookOriginalBandChart_cover
#print axioms bookOriginalBandChart_contMDiffOn
#print axioms bookOriginalBandChart_inverse_clock
#print axioms bookOriginalBandChart_symm_contMDiffOn
#print axioms bookOriginalBandChart_pullback_dtheta_wedge_dh
end CannasHarness.Chapter29LiteralBookSphereOriginalBandCharts

