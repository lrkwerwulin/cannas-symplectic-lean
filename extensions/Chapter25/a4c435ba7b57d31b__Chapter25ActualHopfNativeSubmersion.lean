import CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph

/-! Actual split differential of the original round Hopf projection.
Use the very same original cap diffeomorphism, fixing the phase of the
given total-space point. No abstract product model or new group action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeSubmersion
open Set Function Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfUnitPhaseChartedSpace
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ HopfS2 := bookRoundSphere_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IBP" => ModelWithCorners.prod IB IP

theorem actualCapStereo_target (i : Fin 2) : (actualCapStereo i).target = univ := by
  by_cases hi : i = 0
  · rw [actualCapStereo,if_pos hi,bookNorthSphereChart_target]
  · rw [actualCapStereo,if_neg hi,bookSouthSphereChart_target]

def actualHopfCapOfCoordinate (i : Fin 2) (w : ℂ) : hopfCapOpen i := by
  refine ⟨(actualCapStereo i).symm w, ?_⟩
  change (actualCapStereo i).symm w ∈ cap i
  rw [← actualCapStereo_source i]
  exact (actualCapStereo i).map_target (by rw [actualCapStereo_target]; exact mem_univ w)

theorem actualHopfCapOfCoordinate_contMDiff (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapOpen i)) IB IB ∞ (actualHopfCapOfCoordinate i) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := hopfCapOpen i)]
  intro w
  exact contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
    (by rw [actualCapStereo_target]; exact mem_univ w)

/-- Vary the base in its exact original stereographic coordinate,
holding the actual phase fixed in the already verified product. -/
def actualHopfCoordinateLift (i : Fin 2) (u : UnitPhase) (w : ℂ) : HopfS3 :=
  ((actualCapDiffeomorph i).symm (actualHopfCapOfCoordinate i w,u)).val

theorem actualHopfCoordinateLift_contMDiff (i : Fin 2) (u : UnitPhase) :
    ContMDiff IB IT ∞ (actualHopfCoordinateLift i u) := by
  have hpair : ContMDiff (M' := ↥(hopfCapOpen i) × UnitPhase) IB IBP ∞
      (fun w : ℂ => (actualHopfCapOfCoordinate i w,u)) :=
    (actualHopfCapOfCoordinate_contMDiff i).prodMk contMDiff_const
  have hInv : ContMDiff (M := ↥(hopfCapOpen i) × UnitPhase) (M' := ↥(hopfCapTotalOpen i))
      IBP IT ∞ (fun q => (actualCapDiffeomorph i).symm q) :=
    (actualCapDiffeomorph i).contMDiff_invFun
  exact (contMDiff_subtype_val (U := hopfCapTotalOpen i)).comp (hInv.comp hpair)

theorem actualHopfCoordinateLift_projects (i : Fin 2) (u : UnitPhase) (w : ℂ) :
    actualHopfRound (actualHopfCoordinateLift i u w) = (actualCapStereo i).symm w := by
  have h := actualCapDiffeomorph_over_base i ((actualCapDiffeomorph i).symm
    (actualHopfCapOfCoordinate i w,u))
  rw [Diffeomorph.apply_symm_apply] at h
  exact h.symm

theorem actualHopfCoordinateLift_passes_through (i : Fin 2) (z : hopfCapTotalOpen i) :
    actualHopfCoordinateLift i (actualCapDiffeomorph i z).2
      (actualCapStereo i (actualHopfRound z.val)) = z.val := by
  have hs : actualHopfRound z.val ∈ (actualCapStereo i).source := by
    rw [actualCapStereo_source]
    exact z.property
  have hb : actualHopfCapOfCoordinate i (actualCapStereo i (actualHopfRound z.val)) =
      (actualCapDiffeomorph i z).1 := by
    apply Subtype.ext
    change (actualCapStereo i).symm (actualCapStereo i (actualHopfRound z.val)) =
      (actualCapDiffeomorph i z).1.val
    rw [(actualCapStereo i).left_inv hs,actualCapDiffeomorph_over_base]
  rw [actualHopfCoordinateLift,hb]
  exact congrArg Subtype.val ((actualCapDiffeomorph i).symm_apply_apply z)

/-- The actual manifold derivative of the original projection has a
continuous linear section at every original sphere point. -/
theorem actualHopfRound_mfderiv_split (z : HopfS3) :
    ∃ R : TangentSpace IB (actualHopfRound z) →L[ℝ] TangentSpace IT z,
      (mfderiv IT IB actualHopfRound z).comp R =
        ContinuousLinearMap.id ℝ (TangentSpace IB (actualHopfRound z)) := by
  have hCap : ∃ i : Fin 2, actualHopfRound z ∈ cap i := by
    rcases actualCaps_cover (actualHopfRound z) with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨i,hi⟩ := hCap
  let z₀ : hopfCapTotalOpen i := ⟨z,hi⟩
  let b := actualHopfRound z
  let e := actualCapStereo i
  let a := e b
  let L := actualHopfCoordinateLift i (actualCapDiffeomorph i z₀).2
  have hz : L a = z := actualHopfCoordinateLift_passes_through i z₀
  have hc : actualHopfRound ∘ L = (e.symm : ℂ → HopfS2) :=
    funext (actualHopfCoordinateLift_projects i (actualCapDiffeomorph i z₀).2)
  have hs : b ∈ e.source := by
    change actualHopfRound z ∈ (actualCapStereo i).source
    rwa [actualCapStereo_source]
  have hE : e.MDifferentiable IB IB :=
    mdifferentiable_of_mem_atlas (actualCapStereo_atlas i)
  have hQ : MDifferentiableAt IT IB actualHopfRound (L (e b)) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IB IT L (e b) :=
    (actualHopfCoordinateLift_contMDiff i _).mdifferentiableAt (by simp)
  have hD := mfderiv_comp (e b) hQ hL
  rw [hc] at hD
  let R : TangentSpace IB b →L[ℝ] TangentSpace IT (L (e b)) :=
    (mfderiv IB IT L (e b)).comp (mfderiv IB IB (e : HopfS2 → ℂ) b)
  have hSplit : (mfderiv IT IB actualHopfRound (L (e b))).comp R =
      ContinuousLinearMap.id ℝ (TangentSpace IB b) := by
    change (mfderiv IT IB actualHopfRound (L (e b))).comp
      ((mfderiv IB IT L (e b)).comp (mfderiv IB IB (e : HopfS2 → ℂ) b)) = _
    rw [← ContinuousLinearMap.comp_assoc, ← hD]
    exact hE.symm_comp_deriv hs
  have hz' : L (e b) = z := hz
  rw [hz'] at hSplit
  exact ⟨R,hSplit⟩

theorem actualHopfRound_mfderiv_surjective (z : HopfS3) :
    Surjective (mfderiv IT IB actualHopfRound z) := by
  obtain ⟨R,hR⟩ := actualHopfRound_mfderiv_split z
  intro v
  exact ⟨R v, DFunLike.congr_fun hR v⟩

#print axioms actualHopfCapOfCoordinate_contMDiff
#print axioms actualHopfCoordinateLift_contMDiff
#print axioms actualHopfCoordinateLift_projects
#print axioms actualHopfCoordinateLift_passes_through
#print axioms actualHopfRound_mfderiv_split
#print axioms actualHopfRound_mfderiv_surjective
end CannasHarness.Chapter25ActualHopfNativeSubmersion
