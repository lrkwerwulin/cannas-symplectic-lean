import CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalCentralFiberLocalOrbit
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M]
local notation "D" => CircleProductModel (Fin 2)
local notation "G" => (Fin 2→Circle)
local notation "H" => (Fin 1→Circle)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace (Fin 2)
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup (Fin 2)

theorem originalRankTwo_actualCentralFiberOrbitWithoutGlobalPremises
    (ψ:SmoothAction D G E M) (p:M) (C:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ:ψ.stabilizer p≃*H) (hMark:∀c:H,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hm:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hDim:finrank ℝ E=4) :
    ∃(e:PartialDiffeomorph Iₘ Iₘ M E ∞)(V:Set M),IsOpen V ∧ p∈V ∧ V⊆e.source ∧
      e p=0 ∧ e.symm 0=p ∧ (mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E ∧
      ∀q∈V,μ q=μ p↔q∈ψ.orbit p := by
  have hd : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hDim
  exact exists_actualOriginalCentralFiber_localOrbit ψ p C χ hMark Ω μ hψ hm hEff hd

theorem originalRankTwo_actualPrimitiveBoundsWithOnlyGlobalInputs
    [CompactSpace M]
    (ψ:SmoothAction D G E M) (p:M) (C:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ:ψ.stabilizer p≃*H) (hMark:∀c:H,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hm:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hDim:finrank ℝ E=4)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ)))) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(_b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K (Fin 1) ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃L:ActualIntegralSliceCharacterBasis χ φ A,finrank ℂ W=1 ∧ ∀k:K,∀q:M,
            μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
              μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)) := by
  have hd : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hDim
  simpa only [Fintype.card_fin] using
    exists_actualOriginalPrimitiveGlobalSupports_of_convexPreconnected ψ p C χ hMark Ω μ hψ hm hEff hd hCv hConn

#print axioms originalRankTwo_actualCentralFiberOrbitWithoutGlobalPremises
#print axioms originalRankTwo_actualPrimitiveBoundsWithOnlyGlobalInputs
end RawActualOriginalCentralFiberLocalOrbit
