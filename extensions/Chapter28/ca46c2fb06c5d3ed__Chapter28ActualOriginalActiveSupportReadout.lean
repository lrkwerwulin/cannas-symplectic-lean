import CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
import CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalActiveSupportReadout
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

variable {I J K N F E M:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "D₁" => CircleProductModel (Fin 1)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "I₁" => 𝓘(ℝ,D₁)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance scalarAtlas : ChartedSpace D₁ (Fin 1→Circle) := standardCircleProductChartedSpace (Fin 1)
local instance scalarLie : LieGroup I₁ ∞ (Fin 1→Circle) := standardCircleProductLieGroup (Fin 1)

/-- Exact reverse containment for the actual literal finite lists,
requiring no basis assumption on their active rows. The earlier
forward containment is reused. Every supporting primitive real
column lies in the literal active span, and those columns really
span the entire original full stabilizer line space. -/
theorem actualOriginalPrimitiveActiveSpan_eq_fullStabilizer
    (ψ:SmoothAction Dɢ G E M) (p:M) (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ Ω μ) (C:Basis (I⊕J) ℤ (N→ℤ)) (χ:ψ.stabilizer p≃*(I→Circle))
    (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    {φ:K→↥(ψ.stabilizer p)→ₜ*Circle} {A:Matrix K I ℤ}
    (L:ActualIntegralSliceCharacterBasis χ φ A)
    (ν:F→(N→ℝ)) (bound:F→ℝ) (rows:Finset F)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hGlobal:∀k:K,∀q:M,μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
      μ p (actualMarkedAmbientCircleVelocity C (L.primitive k))) :
    actualFiniteActiveNormalSpan ν bound rows (actualOriginalActiveFaceMoment μ p)=
      fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) := by
  refine le_antisymm (actualOriginalFiniteActiveNormalSpan_le_fullStabilizer ψ p Ω μ hμ ν bound rows hImage) ?_
  rw [←actualOriginalPrimitiveAmbientReal_range C L hMark]
  let U := actualOriginalPrimitiveAmbientReal C L.realEquiv
  let V := actualFiniteActiveNormalSpan ν bound rows (actualOriginalActiveFaceMoment μ p)
  change U.range≤V
  have hp : actualOriginalActiveFaceMoment μ p∈finiteHalfspacePolytope ν bound rows :=
    hImage ▸ mem_range_self p
  have hAxis (k:K) : U (Pi.basisFun ℝ K k)∈V := by
    have hU : U (Pi.basisFun ℝ K k)=realIntegerLatticePoint (actualMarkedAmbientCocharacter C (L.primitive k)) :=
      actualOriginalPrimitiveAmbientReal_unit C L k
    rw [hU]
    apply nativeFinite_support_mem_active_span ν bound rows (actualOriginalActiveFaceMoment μ p) hp
    intro y hy
    rw [←hImage] at hy
    obtain ⟨q,rfl⟩ := hy
    exact hGlobal k q
  intro v hv
  obtain ⟨u,rfl⟩ := hv
  have hM : U u=∑ k:K,u k • U (Pi.basisFun ℝ K k) := by
    calc
      U u=U (∑ k:K,u k • Pi.basisFun ℝ K k) := congrArg U (by
        simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℝ K).sum_repr u).symm)
      _=_ := by simp only [map_sum,map_smul]
  rw [hM]
  exact Submodule.sum_mem V (fun k _↦V.smul_mem _ (hAxis k))

#print axioms actualOriginalPrimitiveActiveSpan_eq_fullStabilizer
end CannasHarness.Chapter28ActualOriginalActiveSupportReadout
