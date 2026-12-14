import CannasHarness.Chapter29LiteralBookSpherePeriodRotation
import CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology Complex
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea

local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₁₂" => ModelWithCorners.prod I₁ I₂

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : IsManifold I₂ 1 BookRoundSphere :=
  IsManifold.of_le (m := 1) (n := ∞) (by simp)

theorem bookSphereRealRotation_in_chart (i : Bool) (t : ℝ) (p : BookRoundSphere) :
    (bookSphereTwoCharts i) (bookSphereRealRotation t p) =
      bookSpherePoleCharacter i t * (bookSphereTwoCharts i) p := by
  cases i
  · exact bookSphereRealRotation_north t p
  · exact bookSphereRealRotation_south t p

theorem bookSphereRealRotation_in_domain (i : Bool) (t : ℝ) (p : BookRoundSphere) :
    bookSphereRealRotation t p ∈ (bookSphereTwoCharts i).source ↔ p ∈ (bookSphereTwoCharts i).source := by
  cases i
  · exact bookSphereRealRotation_north_domain t p
  · exact bookSphereRealRotation_south_domain t p

private theorem bookSphereInverseChart_contMDiff (i : Bool) :
    ContMDiff I₂ I₂ ∞ (bookSphereTwoCharts i).symm := by
  apply contMDiffOn_univ.mp
  rw [← bookSphereTwoCharts_target i]
  exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (bookSphereTwoCharts_mem_atlas i))

def bookSphereRealRotationPair (x : ℝ × BookRoundSphere) : BookRoundSphere :=
  bookSphereRealRotation x.1 x.2

private theorem rotationJoint_on_source (i : Bool) :
    ContMDiffOn I₁₂ I₂ ∞ bookSphereRealRotationPair
      (Prod.snd ⁻¹' (bookSphereTwoCharts i).source) := by
  let e := bookSphereTwoCharts i
  let U : Set (ℝ × BookRoundSphere) := Prod.snd ⁻¹' e.source
  change ContMDiffOn I₁₂ I₂ ∞ bookSphereRealRotationPair U
  have he : ContMDiffOn I₂ I₂ ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (bookSphereTwoCharts_mem_atlas i))
  have hf₁ : ContMDiffOn I₁₂ I₁ ∞ (@Prod.fst ℝ BookRoundSphere) U :=
    contMDiff_fst.contMDiffOn
  have hf₂ : ContMDiffOn I₁₂ I₂ ∞ (fun x : ℝ × BookRoundSphere => e x.2) U := by
    have hs : ContMDiff I₁₂ I₂ ∞ (@Prod.snd ℝ BookRoundSphere) := contMDiff_snd
    exact he.comp hs.contMDiffOn (fun _ hx => hx)
  have hf : ContMDiffOn I₁₂ 𝓘(ℝ,ℝ × ℂ) ∞ (fun x : ℝ × BookRoundSphere => (x.1,e x.2)) U :=
    hf₁.prodMk_space hf₂
  have hc : ContDiff ℝ ∞ (fun x : ℝ × ℂ => bookSpherePoleCharacter i x.1 * x.2) :=
    ((bookSpherePoleCharacter_contDiff i).comp contDiff_fst).mul contDiff_snd
  have hM : ContMDiff 𝓘(ℝ,ℝ × ℂ) I₂ ∞ (fun x : ℝ × ℂ => bookSpherePoleCharacter i x.1 * x.2) :=
    hc.contMDiff
  have hL : ContMDiffOn I₁₂ I₂ ∞ (fun x : ℝ × BookRoundSphere => bookSpherePoleCharacter i x.1 * e x.2) U :=
    hM.comp_contMDiffOn hf
  apply ((bookSphereInverseChart_contMDiff i).comp_contMDiffOn hL).congr
  intro x hx
  change bookSphereRealRotation x.1 x.2 = e.symm (bookSpherePoleCharacter i x.1 * e x.2)
  rw [← bookSphereRealRotation_in_chart i]
  exact (e.left_inv ((bookSphereRealRotation_in_domain i x.1 x.2).mpr hx)).symm

/-- The actual real period-one lift is jointly smooth on the literal
sphere, using only its two already accepted invariant chart windows. -/
theorem bookSphereRealRotation_joint_smooth :
    ContMDiff I₁₂ I₂ ∞ bookSphereRealRotationPair := by
  intro x
  let i := bookSphereChartKind x.2
  have hx : x.2 ∈ (bookSphereTwoCharts i).source := by
    change x.2 ∈ (bookSphereTwoCharts (bookSphereChartKind x.2)).source
    rw [← bookSphereActualChartAt x.2]
    exact mem_chart_source ℂ x.2
  exact (rotationJoint_on_source i).contMDiffAt
    (((bookSphereTwoCharts i).open_source.preimage continuous_snd).mem_nhds hx)

theorem bookSphereRealOrbit_smooth (p : BookRoundSphere) :
    ContMDiff I₁ I₂ ∞ (fun t : ℝ => bookSphereRealRotation t p) := by
  have h : ContMDiff I₁ I₁₂ ∞ (fun t : ℝ => (t,p)) :=
    contMDiff_id.prodMk contMDiff_const
  exact bookSphereRealRotation_joint_smooth.comp h

theorem bookSphereChartClock_hasDerivAt (i : Bool) (p : BookRoundSphere) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (bookSphereTwoCharts i) (bookSphereRealRotation u p))
      (bookSpherePoleCharacter i t * bookSphereRateInPoleChart i * (bookSphereTwoCharts i) p) t := by
  rw [show (fun u : ℝ => (bookSphereTwoCharts i) (bookSphereRealRotation u p)) =
    fun u => bookSpherePoleCharacter i u * (bookSphereTwoCharts i) p from
    funext (fun u => bookSphereRealRotation_in_chart i u p)]
  exact (bookSpherePoleCharacter_hasDerivAt i t).mul_const ((bookSphereTwoCharts i) p)

theorem bookSphereChartClock_zero_hasDerivAt (i : Bool) (p : BookRoundSphere) :
    HasDerivAt (fun t : ℝ => (bookSphereTwoCharts i) (bookSphereRealRotation t p))
      (bookSphereRateInPoleChart i * (bookSphereTwoCharts i) p) 0 := by
  simpa only [bookSpherePoleCharacter_zero,one_mul] using bookSphereChartClock_hasDerivAt i p 0

/-- Actual native generator, differentiating the same real clock at
zero (which is the actual identity rotation). -/
def bookSpherePeriodGenerator (p : BookRoundSphere) : TangentSpace I₂ p :=
  mfderiv I₁ I₂ (fun t : ℝ => bookSphereRealRotation t p) (0 : ℝ) (1 : ℝ)

theorem bookSphereNativeGenerator_in_chart (i : Bool) (p : BookRoundSphere)
    (hp : p ∈ (bookSphereTwoCharts i).source) :
    mfderiv I₂ I₂ (bookSphereTwoCharts i) p (bookSpherePeriodGenerator p) =
      bookSphereRateInPoleChart i * (bookSphereTwoCharts i) p := by
  have hd : MDifferentiableAt I₁ I₂ (fun t : ℝ => bookSphereRealRotation t p) 0 :=
    (bookSphereRealOrbit_smooth p).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I₂ I₂ (bookSphereTwoCharts i) (bookSphereRealRotation 0 p) := by
    rw [bookSphereRealRotation_zero]
    exact mdifferentiableAt_atlas (bookSphereTwoCharts_mem_atlas i) hp
  have h := mfderiv_comp_apply (x := (0 : ℝ)) hc hd (1 : ℝ)
  change mfderiv I₁ I₂ (fun t : ℝ => (bookSphereTwoCharts i) (bookSphereRealRotation t p)) (0 : ℝ) (1 : ℝ) =
    mfderiv I₂ I₂ (bookSphereTwoCharts i) (bookSphereRealRotation 0 p) (bookSpherePeriodGenerator p) at h
  rw [bookSphereRealRotation_zero] at h
  refine h.symm.trans ?_
  let f : ℝ → ℂ := fun t => (bookSphereTwoCharts i) (bookSphereRealRotation t p)
  change (mfderiv I₁ I₂ f 0 : ℝ →L[ℝ] ℂ) (1 : ℝ) = _
  have hm : (mfderiv I₁ I₂ f 0 : ℝ →L[ℝ] ℂ) =
      ContinuousLinearMap.toSpanSingleton ℝ (bookSphereRateInPoleChart i * (bookSphereTwoCharts i) p) :=
    (bookSphereChartClock_zero_hasDerivAt i p).hasFDerivAt.hasMFDerivAt.mfderiv
  have hunit : (ContinuousLinearMap.toSpanSingleton ℝ
      (bookSphereRateInPoleChart i * (bookSphereTwoCharts i) p) : ℝ →L[ℝ] ℂ) (1 : ℝ) =
      bookSphereRateInPoleChart i * (bookSphereTwoCharts i) p := one_smul ℝ _
  exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) hm).trans hunit

#print axioms bookSphereRealRotation_in_chart
#print axioms bookSphereRealRotation_in_domain
#print axioms bookSphereRealRotation_joint_smooth
#print axioms bookSphereRealOrbit_smooth
#print axioms bookSphereChartClock_hasDerivAt
#print axioms bookSphereChartClock_zero_hasDerivAt
#print axioms bookSpherePeriodGenerator
#print axioms bookSphereNativeGenerator_in_chart
end CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
