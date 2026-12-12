import CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
import CannasHarness.Chapter28ActualPrimitiveRestrictedCircleLevels

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualPrimitiveLocalToGlobalSupportBridge
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
open CannasHarness.Chapter28ActualPrimitiveRestrictedCircleLevels
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel (Fin 2)
local notation "D₁" => CircleProductModel (Fin 1)
local notation "G" => (Fin 2→Circle)
local notation "G₁" => (Fin 1→Circle)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "I₁" => 𝓘(ℝ,D₁)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace (Fin 2)
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup (Fin 2)
local instance stockAtlas1 : ChartedSpace D₁ G₁ := standardCircleProductChartedSpace (Fin 1)
local instance stockLie1 : LieGroup I₁ ∞ G₁ := standardCircleProductLieGroup (Fin 1)

theorem originalRankTwo_primitiveGlobalSupportFromExactConditionalInputs
    [T2Space M] [PreconnectedSpace M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (p : M)
    (C : Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ : ψ.stabilizer p≃*G₁) (hMark : ∀c:G₁,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω : SymplecticForm E M) (μ : M→D→L[ℝ]ℝ) (hψ : ψ.IsSymplectic Ω) (hm : IsMomentMap ψ Ω μ)
    (hEff : ∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hDim : finrank ℝ E=4)
    (hImage : Convex ℝ (range μ)) (hFiber : IsPreconnected (μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ))))
    (U : Set M) (hU : IsOpen U) (hpU : p∈U) (hUOrbit : ∀q∈U,μ q=μ p→q∈ψ.orbit p) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(_b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K (Fin 1) ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃L:ActualIntegralSliceCharacterBasis χ φ A, finrank ℂ W=1 ∧ ∀k:K,∀q:M,
            μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
              μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)) := by
  have hDim' : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hDim
  simpa only [Fintype.card_fin] using
    exists_actualOriginalPrimitiveGlobalSupports_of_localCentralOrbit ψ p C χ hMark Ω μ hψ hm hEff
      hDim' hImage hFiber U hU hpU hUOrbit

theorem originalRankTwo_actualRestrictedCircle_and_upperApproach
    (ψ:SmoothAction D G E M) (p:M) (C:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ:ψ.stabilizer p≃*G₁) (hMark:∀c:G₁,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hm:IsMomentMap ψ Ω μ)
    (z:Fin 1→ℤ) (r:ℝ) :
    let σ := actualMarkedClockHom C z
    let ψ₁ := restrictedAction ψ σ (actualMarkedClockHom_smooth C z)
    let μ₁ := restrictedMoment (D':=D₁) μ σ
    let X := actualStockCirclePeriodGenerator
    ψ₁.IsSymplectic Ω ∧ IsMomentMap ψ₁ Ω μ₁ ∧ (∀g:G₁,ψ₁.action g p=p) ∧ X≠0 ∧
      ((fun q:M↦μ₁ q X) ⁻¹' {r})=(fun q:M↦μ q (actualMarkedAmbientCircleVelocity C z)) ⁻¹' {r} ∧
      closure {q:M|r<μ₁ q X}=closure {q:M|r<μ q (actualMarkedAmbientCircleVelocity C z)} := by
  obtain ⟨hΩ,hμ,hFixed,_hrank,hX⟩ := actualMarkedClock_originalCircle_data ψ p C χ hMark Ω μ hψ hm z
  obtain ⟨hLevel,hUpper,_hLower⟩ := actualMarkedClock_scalarLevel_and_sideClosures C z μ r
  exact ⟨hΩ,hμ,hFixed,hX,hLevel,hUpper⟩

#print axioms originalRankTwo_primitiveGlobalSupportFromExactConditionalInputs
#print axioms originalRankTwo_actualRestrictedCircle_and_upperApproach
end RawActualPrimitiveLocalToGlobalSupportBridge
