import CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Filter Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereBandClockJets
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
open CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
open CannasHarness.Chapter29LiteralBookSphereNativeHeightHamilton
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereScalarInverse
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "IE" => 𝓘(ℝ,ℝ×ℝ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace

/-- Open height restriction on the genuine real clock cover. -/
def bookLiteralClockDomain : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo (-1 : ℝ) 1

theorem bookLiteralClockDomain_open : IsOpen bookLiteralClockDomain :=
  isOpen_Ioo.preimage continuous_snd

/-- The ambient extension of the original latitude formula in its
true north inverse chart. Only the stated open height band is used. -/
def bookLiteralSphereClock (q : ℝ × ℝ) : BookRoundSphere :=
  bookNorthSphereChart.symm ((literalBandNorthRadius q.2 : ℂ)*P q.1)

theorem bookLiteralSphereClock_original (q : ℝ × ℝ) (hq : q ∈ bookLiteralClockDomain) :
    bookLiteralSphereClock q =
      (bookOpenSphereBandDiffeomorph (bookSpherePeriodPhase q.1,⟨q.2,hq⟩)).val :=
  (bookOpenBandLatitude_north_inverse (bookSpherePeriodPhase q.1,⟨q.2,hq⟩)).symm

theorem bookLiteralSphereClock_height (q : ℝ × ℝ) (hq : q ∈ bookLiteralClockDomain) :
    bookSphereHeight (bookLiteralSphereClock q) = q.2 := by
  rw [bookLiteralSphereClock_original q hq]
  exact bookOpenSphereBandDiffeomorph_height _

theorem bookLiteralSphereClock_contMDiffAt (q : ℝ × ℝ) (hq : q ∈ bookLiteralClockDomain) :
    ContMDiffAt IE I₂ ∞ bookLiteralSphereClock q := by
  have hr : ContDiffAt ℝ ∞ (fun (y : ℝ×ℝ) => (literalBandNorthRadius y.2 : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q
      ((literalBandNorthRadius_contDiffAt q.2 hq).comp q contDiff_snd.contDiffAt)
  have ht : ContDiffAt ℝ ∞ (fun (y : ℝ×ℝ) => P y.1) q :=
    ((bookSpherePoleCharacter_contDiff false).comp contDiff_fst).contDiffAt
  have hs : ContMDiff I₂ I₂ ∞ bookNorthSphereChart.symm := by
    rw [← contMDiffOn_univ,← bookNorthSphereChart_target]
    exact contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := I₂) (n := ∞) (bookSphereTwoCharts_mem_atlas false))
  exact hs.contMDiffAt.comp q (hr.mul ht).contMDiffAt

theorem bookLiteralSphereClock_add (q : ℝ × ℝ) (hq : q ∈ bookLiteralClockDomain) (s : ℝ) :
    bookLiteralSphereClock (q.1+s,q.2) = bookSphereRealRotation s (bookLiteralSphereClock q) := by
  rw [bookLiteralSphereClock_original (q.1+s,q.2) hq,bookLiteralSphereClock_original q hq]
  change (bookPhysicalLatitudeHomeomorph hq (bookSpherePeriodPhase (q.1+s))).val =
    bookSphereRealRotation s (bookPhysicalLatitudeHomeomorph hq (bookSpherePeriodPhase q.1)).val
  rw [bookPhysicalLatitude_clock hq (q.1+s),bookPhysicalLatitude_clock hq q.1,add_comm q.1 s,
    bookSphereRealRotation_add]

private def timeAdvance (q : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  q + ContinuousLinearMap.inl ℝ ℝ ℝ s

private theorem timeAdvance_eq (q : ℝ × ℝ) (s : ℝ) :
    timeAdvance q s = (q.1+s,q.2) := by
  apply Prod.ext
  · rfl
  · exact add_zero q.2

/-- The first actual clock tangent has precisely the TRUE native
period-one generator, with the original +2π rotation convention. -/
theorem bookLiteralSphereClock_timeJet (q : ℝ × ℝ) (hq : q ∈ bookLiteralClockDomain) :
    mfderiv IE I₂ bookLiteralSphereClock q ((1,0) : ℝ×ℝ) =
      bookSpherePeriodGenerator (bookLiteralSphereClock q) := by
  have h0 : timeAdvance q 0 = q := by rw [timeAdvance_eq,add_zero]
  have ht : HasMFDerivAt I₁ IE (timeAdvance q) (0 : ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    (((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt (x := (0 : ℝ))).const_add q).hasMFDerivAt
  have hD := (bookLiteralSphereClock_contMDiffAt q hq).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) hD ht.mdifferentiableAt h0 (1 : ℝ)
  have hL : (mfderiv I₁ IE (timeAdvance q) 0 : ℝ →L[ℝ] (ℝ×ℝ)) =
      ContinuousLinearMap.inl ℝ ℝ ℝ := ht.mfderiv
  have hT : (mfderiv I₁ IE (timeAdvance q) 0 (1 : ℝ) : ℝ×ℝ) = (1,0) :=
    congrArg (fun A : ℝ →L[ℝ] (ℝ×ℝ) => A (1 : ℝ)) hL
  have he : bookLiteralSphereClock ∘ timeAdvance q =
      fun s : ℝ => bookSphereRealRotation s (bookLiteralSphereClock q) := by
    funext s
    rw [Function.comp_apply,timeAdvance_eq,bookLiteralSphereClock_add q hq]
  let L : (ℝ×ℝ) →L[ℝ] ℂ := mfderiv IE I₂ bookLiteralSphereClock q
  let g0 : ℝ → BookRoundSphere := bookLiteralSphereClock ∘ timeAdvance q
  have ea : L ((1,0) : ℝ×ℝ) = L (mfderiv I₁ IE (timeAdvance q) 0 (1 : ℝ)) :=
    congrArg (fun v : ℝ×ℝ => L v) hT.symm
  have eb : (mfderiv I₁ I₂ g0 0 (1 : ℝ) : ℂ) =
      L (mfderiv I₁ IE (timeAdvance q) 0 (1 : ℝ)) := hc
  have ec : (mfderiv I₁ I₂ g0 0 (1 : ℝ) : ℂ) =
      (bookSpherePeriodGenerator (bookLiteralSphereClock q) : ℂ) :=
    congrArg (fun g : ℝ → BookRoundSphere =>
      (mfderiv I₁ I₂ g 0 (1 : ℝ) : ℂ)) he
  exact ea.trans (eb.symm.trans ec)

/-- The differential of the actual physical height on the actual
clock parametrization is the second-coordinate readout. -/
theorem bookLiteralSphereClock_heightJet (q : ℝ × ℝ) (hq : q ∈ bookLiteralClockDomain) (v : ℝ × ℝ) :
    mfderiv I₂ I₁ bookSphereHeight (bookLiteralSphereClock q)
        (mfderiv IE I₂ bookLiteralSphereClock q v) = v.2 := by
  have he : bookSphereHeight ∘ bookLiteralSphereClock =ᶠ[𝓝 q] (@Prod.snd ℝ ℝ) := by
    filter_upwards [bookLiteralClockDomain_open.mem_nhds hq] with y hy
    exact bookLiteralSphereClock_height y hy
  have hh : HasMFDerivAt IE I₁ (bookSphereHeight ∘ bookLiteralSphereClock) q
      (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq he
  have hL : (mfderiv IE I₁ (bookSphereHeight ∘ bookLiteralSphereClock) q : (ℝ×ℝ) →L[ℝ] ℝ) =
      ContinuousLinearMap.snd ℝ ℝ ℝ := hh.mfderiv
  have hc := mfderiv_comp_apply (x := q)
    (bookPhysicalHeight_contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((bookLiteralSphereClock_contMDiffAt q hq).mdifferentiableAt (by simp)) v
  exact hc.symm.trans (congrArg (fun L : (ℝ×ℝ) →L[ℝ] ℝ => L v) hL)

/-- Positive coefficient, from the literal native Hamilton equation
in the FIRST contraction slot, not from an abstract product form. -/
theorem bookLiteralSphereClock_pairing_one (q : ℝ × ℝ) (hq : q ∈ bookLiteralClockDomain) :
    bookSphereNativeAuthorArea (bookLiteralSphereClock q)
      ![mfderiv IE I₂ bookLiteralSphereClock q ((1,0) : ℝ×ℝ),
        mfderiv IE I₂ bookLiteralSphereClock q ((0,1) : ℝ×ℝ)] = 1 := by
  let p := bookLiteralSphereClock q
  let v : ℂ := mfderiv IE I₂ bookLiteralSphereClock q ((0,1) : ℝ×ℝ)
  let u : ℂ := mfderiv IE I₂ bookLiteralSphereClock q ((1,0) : ℝ×ℝ)
  have ht : u = (bookSpherePeriodGenerator p : ℂ) := bookLiteralSphereClock_timeJet q hq
  have hh : (mfderiv I₂ I₁ bookSphereHeight p v : ℝ) = (1 : ℝ) :=
    bookLiteralSphereClock_heightJet q hq ((0,1) : ℝ×ℝ)
  have hA : bookSphereNativeAuthorArea p ![u,v] =
      bookSphereNativeAuthorArea p ![bookSpherePeriodGenerator p,v] :=
    congrArg (fun a : ℂ => bookSphereNativeAuthorArea p ![a,v]) ht
  have hB : bookSphereNativeAuthorArea p ![bookSpherePeriodGenerator p,v] =
      (mfderiv I₂ I₁ bookSphereHeight p v : ℝ) :=
    bookSphereNativeHeight_hamiltonian p v
  exact hA.trans (hB.trans hh)

#print axioms bookLiteralSphereClock_original
#print axioms bookLiteralSphereClock_height
#print axioms bookLiteralSphereClock_contMDiffAt
#print axioms bookLiteralSphereClock_add
#print axioms bookLiteralSphereClock_timeJet
#print axioms bookLiteralSphereClock_heightJet
#print axioms bookLiteralSphereClock_pairing_one
end CannasHarness.Chapter29LiteralBookSphereBandClockJets

