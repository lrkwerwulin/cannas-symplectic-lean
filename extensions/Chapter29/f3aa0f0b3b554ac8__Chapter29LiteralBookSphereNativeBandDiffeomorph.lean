import CannasHarness.Chapter29LiteralBookSphereVariableBand
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Filter Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereScalarInverse
open CannasHarness.Chapter29LiteralBookSphereVariableBand

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "IP" => ModelWithCorners.prod I₁ I₁
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold I₁ ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

theorem bookOpenBandPhysicalHeight_contMDiff :
    ContMDiff I₂ I₁ ∞ (fun p : BookOpenSphereBand => bookSphereHeight p.val) :=
  bookPhysicalHeight_contMDiff.comp contMDiff_subtype_val

theorem bookOpenBandNorthCoordinate_contMDiff :
    ContMDiff I₂ I₂ ∞ (fun p : BookOpenSphereBand => bookNorthSphereChart p.val) := by
  intro p
  have he := IsManifold.subset_maximalAtlas (I := I₂) (n := ∞) (bookSphereTwoCharts_mem_atlas false)
  have hp := bookOpenBand_north_source p
  exact (contMDiffAt_of_mem_maximalAtlas he hp).comp p
    (contMDiff_subtype_val (I := I₂) (U := bookSphereOpenBand)).contMDiffAt

/-- Removing the true north radius is smooth away from the two
physical poles. This is still a complex-valued readout. -/
theorem bookOpenBandPhase_value_contMDiff :
    ContMDiff I₂ I₂ ∞ (fun p : BookOpenSphereBand => (bookOpenBandPhase p).val) := by
  let Z := fun p : BookOpenSphereBand => bookNorthSphereChart p.val
  let R := fun p : BookOpenSphereBand => (literalBandNorthRadius (bookSphereHeight p.val) : ℂ)
  have he : (fun p : BookOpenSphereBand => (bookOpenBandPhase p).val) = fun p => Z p / R p :=
    funext bookOpenBandPhase_north
  rw [he]
  have hR : ContMDiff I₂ I₂ ∞ R := by
    intro p
    exact Complex.ofRealCLM.contMDiffAt.comp p
      ((literalBandNorthRadius_contDiffAt (bookSphereHeight p.val) p.property).contMDiffAt.comp p
        bookOpenBandPhysicalHeight_contMDiff.contMDiffAt)
  have hP : ContMDiff I₂ 𝓘(ℝ,ℂ × ℂ) ∞ (fun p : BookOpenSphereBand => (Z p,R p)) :=
    bookOpenBandNorthCoordinate_contMDiff.prodMk_space hR
  intro p
  have hr : R p ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bookLatitudeNorthRadius_pos (bookSphereHeight p.val) p.property).ne'
  have hf : ContDiffAt ℝ ∞ (Prod.fst : ℂ × ℂ → ℂ) (Z p,R p) := contDiff_fst.contDiffAt
  have hs : ContDiffAt ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ) (Z p,R p) := contDiff_snd.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => w.1/w.2) (Z p,R p) := by
    simpa only [div_eq_mul_inv] using hf.mul (hs.inv hr)
  exact hd.contMDiffAt.comp p hP.contMDiffAt

theorem bookNativePhaseBranch_fderivative (k : Bool) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (phaseChartParameter k s).val)
      (phaseChartSign k * (P t * bookSpherePeriodRate)) t := by
  change HasDerivAt (fun s : ℝ => phaseChartSign k * bookSpherePoleCharacter false s)
    (phaseChartSign k * (bookSpherePoleCharacter false t * bookSphereRateInPoleChart false)) t
  exact (bookSpherePoleCharacter_hasDerivAt false t).const_mul (phaseChartSign k)

private theorem phaseBranch_velocity_nonzero (k : Bool) (t : ℝ) :
    phaseChartSign k * (P t * bookSpherePeriodRate) ≠ 0 := by
  have hk : phaseChartSign k ≠ 0 := by cases k <;> norm_num [phaseChartSign]
  exact mul_ne_zero hk (mul_ne_zero (phaseClock_ne_zero t) Complex.two_pi_I_ne_zero)

/-- On the literal phase chart around a point of the original band,
choose one actual real complex component with nonzero clock derivative.
Its genuine local inverse reads the true angle, proving smoothness without
any analyticity assumption about the principal argument at the cut. -/
theorem bookOpenBandPhase_contMDiff :
    ContMDiff I₂ I₁ ∞ bookOpenBandPhase := by
  intro p
  obtain ⟨k,hk⟩ : ∃ k : Bool, bookOpenBandPhase p ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover (bookOpenBandPhase p) with he|he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  let e := bookPhaseClockChart k
  let g := e ∘ bookOpenBandPhase
  let c := phaseChartSign k * (P (g p) * bookSpherePeriodRate)
  have hC : c ≠ 0 := phaseBranch_velocity_nonzero k (g p)
  obtain ⟨L,hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L c ≠ 0 := by
    by_cases hre : c.re = 0
    · refine ⟨Complex.imCLM,?_⟩
      intro him
      exact hC (Complex.ext hre him)
    · exact ⟨Complex.reCLM,hre⟩
  let f := fun t : ℝ => L (phaseChartParameter k t).val
  let h := fun y : BookOpenSphereBand => L (bookOpenBandPhase y).val
  have hf : ContDiffAt ℝ ∞ f (g p) :=
    (L.contDiff.comp (phaseChartParameter_contDiff k)).contDiffAt
  have hd : HasDerivAt f (L c) (g p) :=
    (L.hasFDerivAt (x := (phaseChartParameter k (g p)).val)).comp_hasDerivAt (g p)
      (bookNativePhaseBranch_fderivative k (g p))
  have hg : ContinuousAt g p :=
    (e.continuousAt hk).comp bookOpenBandPhase_continuous.continuousAt
  have hh : ContMDiffAt I₂ I₁ ∞ h p :=
    L.contMDiffAt.comp p bookOpenBandPhase_value_contMDiff.contMDiffAt
  have ha : ∀ᶠ y in 𝓝 p, bookOpenBandPhase y ∈ e.source :=
    bookOpenBandPhase_continuous.continuousAt.eventually (e.open_source.mem_nhds hk)
  have he : (fun y => f (g y)) =ᶠ[𝓝 p] h := by
    filter_upwards [ha] with y hy
    change L ((e.symm (e (bookOpenBandPhase y))).val) = L (bookOpenBandPhase y).val
    rw [e.left_inv hy]
  have hgs : ContMDiffAt I₂ I₁ ∞ g p :=
    contMDiffAt_scalar_readout hf hd hL hg hh he
  have he' := IsManifold.subset_maximalAtlas (I := I₁) (n := ∞) (bookPhaseClockChart_mem_atlas k)
  have hr : ContMDiffAt I₁ I₁ ∞ e.symm (g p) :=
    contMDiffAt_symm_of_mem_maximalAtlas he' (e.map_source hk)
  apply (hr.comp p hgs).congr_of_eventuallyEq
  filter_upwards [ha] with y hy
  exact (e.left_inv hy).symm

theorem bookOpenBandHeight_contMDiff :
    ContMDiff I₂ I₁ ∞ bookOpenBandHeight :=
  (ContMDiff.subtypeVal_comp_iff bookOpenHeights bookOpenBandHeight).mp bookOpenBandPhysicalHeight_contMDiff

theorem bookOpenBandLatitude_original_contMDiff :
    ContMDiff IP I₂ ∞ (fun x : BookPhaseHeight => (bookOpenBandLatitude x).val) := by
  have hr : ContMDiff IP I₂ ∞ (fun x : BookPhaseHeight => (literalBandNorthRadius x.2.val : ℂ)) := by
    intro x
    have hsub : ContMDiff IP I₁ ∞ (fun y : BookPhaseHeight => y.2.val) :=
      (contMDiff_subtype_val (I := I₁) (U := bookOpenHeights)).comp contMDiff_snd
    exact Complex.ofRealCLM.contMDiffAt.comp x
      ((literalBandNorthRadius_contDiffAt x.2.val x.2.property).contMDiffAt.comp x hsub.contMDiffAt)
  have hu : ContMDiff IP I₂ ∞ (fun x : BookPhaseHeight => x.1.val) :=
    bookNativeUnitPhase_val_contMDiff.comp contMDiff_fst
  have hP : ContMDiff IP 𝓘(ℝ,ℂ × ℂ) ∞ (fun x : BookPhaseHeight =>
      ((literalBandNorthRadius x.2.val : ℂ),x.1.val)) := hr.prodMk_space hu
  have hmul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1*z.2) := contDiff_fst.mul contDiff_snd
  have hs : ContMDiff I₂ I₂ ∞ bookNorthSphereChart.symm := by
    rw [← contMDiffOn_univ,← bookNorthSphereChart_target]
    exact contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := I₂) (n := ∞) (bookSphereTwoCharts_mem_atlas false))
  have he : (fun x : BookPhaseHeight => (bookOpenBandLatitude x).val) =
      fun x => bookNorthSphereChart.symm ((literalBandNorthRadius x.2.val : ℂ)*x.1.val) :=
    funext bookOpenBandLatitude_north_inverse
  rw [he]
  exact hs.comp (hmul.contMDiff.comp hP)

theorem bookOpenBandLatitude_contMDiff : ContMDiff IP I₂ ∞ bookOpenBandLatitude :=
  (ContMDiff.subtypeVal_comp_iff bookSphereOpenBand bookOpenBandLatitude).mp
    bookOpenBandLatitude_original_contMDiff

/-- Actual smooth product over the whole regular interval, with the
unchanged sphere atlas restricted to its original true open band. -/
def bookOpenSphereBandDiffeomorph : BookPhaseHeight ≃ₘ⟮IP,I₂⟯ BookOpenSphereBand where
  toEquiv := bookOpenSphereBandHomeomorph.toEquiv
  contMDiff_toFun := bookOpenBandLatitude_contMDiff
  contMDiff_invFun := bookOpenBandPhase_contMDiff.prodMk bookOpenBandHeight_contMDiff

theorem bookOpenSphereBandDiffeomorph_height (x : BookPhaseHeight) :
    bookSphereHeight (bookOpenSphereBandDiffeomorph x).val = x.2.val :=
  bookOpenBandLatitude_height x

#print axioms bookOpenBandPhysicalHeight_contMDiff
#print axioms bookOpenBandNorthCoordinate_contMDiff
#print axioms bookOpenBandPhase_value_contMDiff
#print axioms bookNativePhaseBranch_fderivative
#print axioms bookOpenBandPhase_contMDiff
#print axioms bookOpenBandHeight_contMDiff
#print axioms bookOpenBandLatitude_original_contMDiff
#print axioms bookOpenBandLatitude_contMDiff
#print axioms bookOpenSphereBandDiffeomorph
#print axioms bookOpenSphereBandDiffeomorph_height
end CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph

