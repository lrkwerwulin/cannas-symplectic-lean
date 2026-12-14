import CannasHarness.Chapter29LiteralBookSphereOriginalBandCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereScalarInverse
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph
open CannasHarness.Chapter29LiteralBookSphereBandClockJets
open CannasHarness.Chapter29LiteralBookSphereClockWedge
open CannasHarness.Chapter29LiteralBookSphereOriginalBandCharts

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "IE" => 𝓘(ℝ,ℝ×ℝ)
local notation "IP" => ModelWithCorners.prod I₁ I₁
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace

theorem raw_whole_variable_band :
    Nonempty (BookPhaseHeight ≃ₘ⟮IP,I₂⟯ BookOpenSphereBand) :=
  ⟨bookOpenSphereBandDiffeomorph⟩

theorem raw_whole_original_readouts (x : BookPhaseHeight) :
    bookSphereHeight (bookOpenSphereBandDiffeomorph x).val = x.2.val ∧
    bookNorthSphereChart (bookOpenSphereBandDiffeomorph x).val =
      (literalBandNorthRadius x.2.val : ℂ)*x.1.val :=
  ⟨bookOpenSphereBandDiffeomorph_height x,bookOpenBandLatitude_north x⟩

theorem raw_native_band_inverse_return (p : BookOpenSphereBand) :
    bookOpenSphereBandDiffeomorph (bookOpenBandPhase p,bookOpenBandHeight p) = p :=
  bookOpenSphereBandDiffeomorph.apply_symm_apply p

theorem raw_original_clock_generator (q : ℝ×ℝ) (hq : q ∈ bookLiteralClockDomain) :
    mfderiv IE I₂ bookLiteralSphereClock q ((1,0) : ℝ×ℝ) =
      bookSpherePeriodGenerator (bookLiteralSphereClock q) :=
  bookLiteralSphereClock_timeJet q hq

theorem raw_original_clock_wedge (q : ℝ×ℝ) (hq : q ∈ bookLiteralClockDomain) (u v : ℝ×ℝ) :
    bookSphereNativeAuthorArea (bookLiteralSphereClock q)
      ![mfderiv IE I₂ bookLiteralSphereClock q u,mfderiv IE I₂ bookLiteralSphereClock q v] =
      u.1*v.2-u.2*v.1 :=
  bookLiteralSphereClock_pullback_dtheta_wedge_dh q hq u v

theorem raw_native_clock_chart_cover (p : BookOpenSphereBand) :
    ∃ k : Bool, p ∈ (bookOriginalBandChart k).source :=
  bookOriginalBandChart_cover p

theorem raw_native_clock_chart_both_smooth (k : Bool) :
    ContMDiffOn I₂ IE ∞ (bookOriginalBandChart k) (bookOriginalBandChart k).source ∧
    ContMDiffOn IE I₂ ∞ (bookOriginalBandChart k).symm (bookOriginalBandChart k).target :=
  ⟨bookOriginalBandChart_contMDiffOn k,bookOriginalBandChart_symm_contMDiffOn k⟩

theorem raw_literal_chart_positive_time_then_height (k : Bool) (q : ℝ×ℝ)
    (hq : q ∈ (bookOriginalBandChart k).target) :
    bookSphereNativeAuthorArea ((bookOriginalBandChart k).symm q).val
      ![mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q ((1,0) : ℝ×ℝ),
        mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q ((0,1) : ℝ×ℝ)] =
        1 :=
  (bookOriginalBandChart_pullback_dtheta_wedge_dh k q hq (1,0) (0,1)).trans (by norm_num)

theorem raw_literal_chart_negative_height_then_time (k : Bool) (q : ℝ×ℝ)
    (hq : q ∈ (bookOriginalBandChart k).target) :
    bookSphereNativeAuthorArea ((bookOriginalBandChart k).symm q).val
      ![mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q ((0,1) : ℝ×ℝ),
        mfderiv IE I₂ (fun y : ℝ×ℝ => ((bookOriginalBandChart k).symm y).val) q ((1,0) : ℝ×ℝ)] =
        -1 :=
  (bookOriginalBandChart_pullback_dtheta_wedge_dh k q hq (0,1) (1,0)).trans (by norm_num)

#print axioms raw_whole_variable_band
#print axioms raw_whole_original_readouts
#print axioms raw_native_band_inverse_return
#print axioms raw_original_clock_generator
#print axioms raw_original_clock_wedge
#print axioms raw_native_clock_chart_cover
#print axioms raw_native_clock_chart_both_smooth
#print axioms raw_literal_chart_positive_time_then_height
#print axioms raw_literal_chart_negative_height_then_time

