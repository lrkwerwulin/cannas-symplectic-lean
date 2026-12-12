import CannasHarness.Chapter28ActualOriginalLiteralActiveNormalMatch

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalLiteralActiveNormalMatch
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalLiteralActiveNormalMatch

variable {E M F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M] [CompactSpace M]
local notation "D" => CircleProductModel (Fin 2)
local notation "D★" => (D→L[ℝ]ℝ)
local notation "G" => (Fin 2→Circle)
local notation "H" => (Fin 1→Circle)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace (Fin 2)
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup (Fin 2)

theorem rankTwo_originalLiteralActiveSpan_noChosenRowsBasis
    (ψ:SmoothAction D G E M) (p:M) (C:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ:ψ.stabilizer p≃*H) (hMark:∀c:H,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hm:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hDim:finrank ℝ E=4)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F→(Fin 2→ℝ)) (bound:F→ℝ) (rows:Finset F)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows) :
    actualFiniteActiveNormalSpan ν bound rows (actualOriginalActiveFaceMoment μ p)=
      fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) := by
  have hD : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hDim
  exact actualOriginalLiteralActiveSpan_eq_fullStabilizer ψ p C χ hMark Ω μ hψ hm hEff hD
    hCv hConn ν bound rows hImage

theorem rankTwo_originalLiteralBookNormal_andNativePhase
    (ψ:SmoothAction D G E M) (p:M) (C:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ:ψ.stabilizer p≃*H) (hMark:∀c:H,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hm:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hDim:finrank ℝ E=4)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F→(Fin 2→ℝ)) (bound:F→ℝ) (rows:Finset F) (idx:Fin 1→F)
    (B:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ)) (R:Basis (Fin 1⊕Fin 1) ℝ (Fin 2→ℝ))
    (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i,idx i∈rows) (hRow:∀i,R (Sum.inl i)=ν (idx i))
    (hAct:∀i,actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K (Fin 1) ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃(L:ActualIntegralSliceCharacterBasis χ φ A)(e:Fin 1≃K),
          B (Sum.inl 0)=actualMarkedAmbientCocharacter C (L.primitive (e 0)) ∧
          range (actualMarkedActiveDiskMonomial B)=(ψ.stabilizer p:Set G) ∧
          (∀a:H,(mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B a)) p:E→L[ℝ]E)
            (b (e 0)).val=((a 0:ℂ) • b (e 0)).val) := by
  have hd : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hDim
  obtain ⟨W,P,K,hK,b,φ,A,L,e,_hRank,hMatch,_hMark,hRange,_hClosed,hAct'⟩ :=
    exists_actualOriginalLiteralActiveNormalMatch ψ p C χ hMark Ω μ hψ hm hEff hd hCv hConn
      ν bound rows idx B R hR hImage hIdx hRow hAct hCover
  exact ⟨W,P,K,hK,b,φ,A,L,e,hMatch 0,hRange,fun a↦hAct' a 0⟩

#print axioms rankTwo_originalLiteralActiveSpan_noChosenRowsBasis
#print axioms rankTwo_originalLiteralBookNormal_andNativePhase
end RawActualOriginalLiteralActiveNormalMatch
