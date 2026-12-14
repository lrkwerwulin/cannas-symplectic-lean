import CannasHarness.Chapter25ActualHopfNativeCaps
import CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters

/-! On either actual Hopf cap total space, the literal complex pivot's
normalized phase is smooth into the true geometric unit circle. Reuse
the exact native circle and generic normalization from Chapter 29,
not its different author interval level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeCapPhase
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  bookNativeUnitPhaseChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IW" => 𝓘(ℝ,ComplexPair)
local notation "IP" => 𝓘(ℝ,ℝ)

/-- The original complex unit phase and the old round circle are exactly
the same subset of ℂ, expressed once by norm and once by distance. -/
theorem hopfUnitPhase_same_carrier :
    ({u : ℂ | ‖u‖ = 1} : Set ℂ) = Metric.sphere (0 : ℂ) 1 := by
  ext u
  simp only [mem_setOf_eq, Metric.mem_sphere, dist_zero_right]

@[implicit_reducible]
private def transportPhaseAtlas (s : Set ℂ) (h : s = Metric.sphere (0 : ℂ) 1) :
    ChartedSpace ℝ s := by
  subst s
  exact bookNativeUnitPhaseChartedSpace

private def transportPhase (s : Set ℂ) (h : s = Metric.sphere (0 : ℂ) 1)
    (u : BookUnitPhase) : s :=
  ⟨u.val, h.symm ▸ u.property⟩

private theorem transportPhase_contMDiff (s : Set ℂ) (h : s = Metric.sphere (0 : ℂ) 1) :
    letI := transportPhaseAtlas s h
    ContMDiff IP IP ∞ (transportPhase s h) := by
  subst s
  exact contMDiff_id

private theorem transportPhase_isManifold (s : Set ℂ) (h : s = Metric.sphere (0 : ℂ) 1) :
    letI := transportPhaseAtlas s h
    IsManifold IP ∞ s := by
  subst s
  exact bookNativeUnitPhase_isManifold

private theorem transportPhase_val_contMDiff (s : Set ℂ) (h : s = Metric.sphere (0 : ℂ) 1) :
    letI := transportPhaseAtlas s h
    ContMDiff IP IB ∞ (Subtype.val : s → ℂ) := by
  subst s
  exact bookNativeUnitPhase_val_contMDiff

@[implicit_reducible]
def hopfUnitPhaseChartedSpace : ChartedSpace ℝ UnitPhase :=
  transportPhaseAtlas _ hopfUnitPhase_same_carrier

attribute [local instance] hopfUnitPhaseChartedSpace

theorem hopfUnitPhase_isManifold : IsManifold IP ∞ UnitPhase :=
  transportPhase_isManifold _ hopfUnitPhase_same_carrier

def hopfUnitPhaseOfBook : BookUnitPhase → UnitPhase :=
  transportPhase _ hopfUnitPhase_same_carrier

theorem hopfUnitPhaseOfBook_contMDiff : ContMDiff IP IP ∞ hopfUnitPhaseOfBook :=
  transportPhase_contMDiff _ hopfUnitPhase_same_carrier

theorem hopfUnitPhase_val_contMDiff : ContMDiff IP IB ∞ (Subtype.val : UnitPhase → ℂ) :=
  transportPhase_val_contMDiff _ hopfUnitPhase_same_carrier

theorem actualHopfS3_val_contMDiff :
    ContMDiff IT IW ∞ (Subtype.val : HopfS3 → ComplexPair) := by
  intro z
  rw [contMDiffAt_iff_source]
  let e := chartAt X3 z
  obtain ⟨s,hs,he⟩ : ∃ (s : ℝ) (hs : s^2 = 1), e = hopfS3Stereo s hs :=
    chart_mem_atlas X3 z
  have hh : (Subtype.val : HopfS3 → ComplexPair) ∘ (extChartAt IT z).symm =
      complexCoordinatesInStereo s := by
    change (Subtype.val : HopfS3 → ComplexPair) ∘ (e.extend IT).symm = _
    rw [he]
    exact funext (hopfS3Stereo_inverse_coordinate s hs)
  rw [hh]
  exact ((hopfUnrealify.contDiff.comp (actual_stereo_from_ambient_smooth s)).contMDiff _).contMDiffWithinAt

theorem actualCapPivot_contMDiff (i : Fin 2) :
    ContMDiff IT IB ∞ (fun z : hopfCapTotalOpen i => z.val.val i) :=
  (ContinuousLinearMap.proj i : ComplexPair →L[ℝ] ℂ).contMDiff.comp
    (actualHopfS3_val_contMDiff.comp (contMDiff_subtype_val (U := hopfCapTotalOpen i)))

theorem actualCapPivot_nonzero (i : Fin 2) (z : hopfCapTotalOpen i) :
    z.val.val i ≠ 0 := (actualCapTotal_pivot_iff i z.val).1 z.property

/-- It is the same positive normalization as the original cap map,
not a choice of a global real lift. -/
theorem actualCapUnitPhase_eq_generic (i : Fin 2) (z : hopfCapTotalOpen i) :
    capUnitPhase i z = hopfUnitPhaseOfBook (bookUnitize (z.val.val i)) := by
  apply Subtype.ext
  change z.val.val i / (‖z.val.val i‖ : ℂ) = bookUnitizeValue (z.val.val i)
  exact (bookUnitizeValue_of_ne (actualCapPivot_nonzero i z)).symm

theorem actualCapUnitPhase_contMDiff (i : Fin 2) :
    ContMDiff IT IP ∞ (fun z : hopfCapTotalOpen i => capUnitPhase i z) := by
  have h : (fun z : hopfCapTotalOpen i => capUnitPhase i z) =
      fun z : hopfCapTotalOpen i => hopfUnitPhaseOfBook (bookUnitize (z.val.val i)) :=
    funext (actualCapUnitPhase_eq_generic i)
  rw [h]
  intro z
  have h₀ := (bookNativeUnitize_contMDiffAt (z.val.val i) (actualCapPivot_nonzero i z)).comp z
    (actualCapPivot_contMDiff i).contMDiffAt
  exact hopfUnitPhaseOfBook_contMDiff.contMDiffAt.comp z h₀

theorem actualCapProjection_contMDiff (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapOpen i)) IT IB ∞
      (fun z : hopfCapTotalOpen i => capProjection i z) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := hopfCapOpen i)]
  exact actualHopfRound_contMDiff.comp (contMDiff_subtype_val (U := hopfCapTotalOpen i))

theorem actualCapTrivialization_forward_contMDiff (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapOpen i) × UnitPhase) IT (ModelWithCorners.prod IB IP) ∞
      (fun z : hopfCapTotalOpen i => actualCapTrivialization i z) :=
  (actualCapProjection_contMDiff i).prodMk (actualCapUnitPhase_contMDiff i)

#print axioms hopfUnitPhase_same_carrier
#print axioms hopfUnitPhase_isManifold
#print axioms hopfUnitPhase_val_contMDiff
#print axioms actualHopfS3_val_contMDiff
#print axioms actualCapPivot_contMDiff
#print axioms actualCapUnitPhase_eq_generic
#print axioms actualCapUnitPhase_contMDiff
#print axioms actualCapProjection_contMDiff
#print axioms actualCapTrivialization_forward_contMDiff
end CannasHarness.Chapter25ActualHopfNativeCapPhase
