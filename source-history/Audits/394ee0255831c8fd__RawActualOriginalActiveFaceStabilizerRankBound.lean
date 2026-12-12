import CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualMarkedStabilizerFullLineRank
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

variable {I J N E M F:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "V" => (N→ℝ)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Independent original RAW: if the original full mark has zero
dimension, not even one nonzero real bound normal is active at the
same original point. This does not assume irredundancy or the
toric half-dimensional property. -/
theorem raw_actualOriginal_zeroMark_no_nonzero_activeNormal
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ)
    (ν:F→V) (b:F→ℝ) (rows:Finset F)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν b rows)
    (hZero:Fintype.card I=0) :
    ∀a∈rows,actualOriginalActiveFaceMoment μ p (ν a)=b a→ν a=0 := by
  let x := actualOriginalActiveFaceMoment μ p
  let L := fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))
  have d := actualMarkedStabilizerFullLine_finrank C (ψ.stabilizer p) χ hMark
  rw [hZero] at d
  have hBot : L=⊥ := Submodule.finrank_eq_zero.mp d
  have hSpan := actualOriginalFiniteActiveNormalSpan_le_fullStabilizer ψ p Ω μ hμ ν b rows hImage
  intro a ha he
  have hx : ν a∈actualFiniteActiveNormalSpan ν b rows x :=
    Submodule.subset_span ⟨a,ha,he,rfl⟩
  have hy : ν a∈L := hSpan hx
  simpa [hBot] using hy

#print axioms raw_actualOriginal_zeroMark_no_nonzero_activeNormal
end CannasHarness.RawActualOriginalActiveFaceStabilizerRankBound
