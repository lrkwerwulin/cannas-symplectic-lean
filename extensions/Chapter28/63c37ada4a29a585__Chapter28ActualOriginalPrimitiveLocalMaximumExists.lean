import CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximumExists
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum

variable {I J N E M:Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The genuine primitive moment components have original local
maxima from the raw toric original assumptions. Neither the
weight frame, fixed complement, area positivity, moment extremum,
nor any global moment polytope assertion is an extra input. -/
theorem exists_actualOriginalPrimitiveMomentLocalMaxima
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃ (K:Type)(hK:Finite K)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃ (L:ActualIntegralSliceCharacterBasis χ φ A) (e:PartialDiffeomorph Iₘ Iₘ M E ∞),
          finrank ℂ W=Fintype.card I ∧ p∈e.source ∧ e p=0 ∧ e.symm 0=p ∧
          ∀ k:K,
            let m := fun q:M↦μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))
            ∃(c:E→L[ℝ]ℂ)(A:ℂ→L[ℝ]E)(V:Set M),
              (∀z:ℂ,A z=(z • b k:W).val) ∧ (∀z:ℂ,c (A z)=z) ∧
              IsOpen V ∧ p∈V ∧ V⊆e.source ∧ IsLocalMax m p ∧
                ∀q∈V,m q=m p↔c (e q)=0 := by
  obtain ⟨W,Q,P,K,hK,b,φ,A,L,hUW,_hD,hB,hW,hQ,hPhase,_hAmbient⟩ :=
    exists_actualOriginalNativeSliceIntegralCharacterBasis ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨e,hp,h0,hBase,hLocal⟩ :=
    actualOriginalPrimitiveMoment_local_maximum ψ p C χ hMark Ω μ hψ hμ W Q P L hUW hB hQ b hPhase
  exact ⟨W,P,K,hK,b,φ,A,L,e,hW,hp,h0,hBase,hLocal⟩

#print axioms exists_actualOriginalPrimitiveMomentLocalMaxima
end CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximumExists
