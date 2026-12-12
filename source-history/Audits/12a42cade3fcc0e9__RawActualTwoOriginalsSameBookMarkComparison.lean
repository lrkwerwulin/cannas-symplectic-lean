import CannasHarness.Chapter28ActualOriginalSameBookMarkComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualTwoOriginalsSameBookMarkComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualOriginalLiteralBookRawTube
open CannasHarness.Chapter28ActualOriginalSameBookMarkComparison

variable {F₀ E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M] [CompactSpace M]
local notation "Dɢ" => CircleProductModel (Fin 2)
local notation "G" => (Fin 2→Circle)
local notation "D★" => (Dɢ→L[ℝ]ℝ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace (Fin 2)
local instance stockLie : LieGroup 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductLieGroup (Fin 2)

theorem rankTwo_oneFacet_actualOriginalSignedTubeInUnchangedMark
    (ψ:SmoothAction Dɢ G E M) (p:M) (C₀:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ₀:ψ.stabilizer p≃*(Fin 1→Circle))
    (hMark₀:∀a:Fin 1→Circle,(χ₀.symm a).val=actualMarkedActiveDiskMonomial C₀ a)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀x:M,ψ.action g x=x)→g=1) (hToric:finrank ℝ E=4)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F₀→(Fin 2→ℝ)) (bound:F₀→ℝ) (rows:Finset F₀) (idx:Fin 1→F₀)
    (B:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ)) (R:Basis (Fin 1⊕Fin 1) ℝ (Fin 2→ℝ)) (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i:Fin 1,idx i∈rows) (hRow:∀i:Fin 1,R (Sum.inl i)=ν (idx i))
    (hAct:∀i:Fin 1,actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx) :
    ∃(Y:Submodule ℝ E)(A:ActualRawMarkedStockTube (Y:=Y) B R ψ Ω),
      A.chart (1,0)=p ∧ range (fun l:(Fin 1→Circle)↦A.chart (l,0))=ψ.orbit p ∧
      ∀g:G,∀x∈A.chart.target,ψ.action g x∈A.chart.target := by
  have hD : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hToric
  obtain ⟨Y,_χ,A,_hMark,hBase,hOrb,hInv⟩ :=
    exists_actualOriginalLiteralBookRawTube ψ p C₀ χ₀ hMark₀
      Ω μ hψ hμ hEff hD hCv hConn ν bound rows idx B R hR hImage hIdx hRow hAct hCover
  exact ⟨Y,A,hBase,hOrb,hInv⟩

variable {E' M':Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M']
  [T2Space M'] [PreconnectedSpace M'] [CompactSpace M']
local notation "Iₘ'" => 𝓘(ℝ,E')

theorem rankTwo_oneFacet_twoActualOriginalSystemsSaturatedComparison
    (ψ:SmoothAction Dɢ G E M) (p:M) (C₀:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ₀:ψ.stabilizer p≃*(Fin 1→Circle))
    (hMark₀:∀a:Fin 1→Circle,(χ₀.symm a).val=actualMarkedActiveDiskMonomial C₀ a)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀x:M,ψ.action g x=x)→g=1) (hToric:finrank ℝ E=4)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F₀→(Fin 2→ℝ)) (bound:F₀→ℝ) (rows:Finset F₀) (idx:Fin 1→F₀)
    (B:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ)) (R:Basis (Fin 1⊕Fin 1) ℝ (Fin 2→ℝ)) (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i:Fin 1,idx i∈rows) (hRow:∀i:Fin 1,R (Sum.inl i)=ν (idx i))
    (hAct:∀i:Fin 1,actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx)
    (ψ':SmoothAction Dɢ G E' M') (q:M') (C₁:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ₁:ψ'.stabilizer q≃*(Fin 1→Circle))
    (hMark₁:∀a:Fin 1→Circle,(χ₁.symm a).val=actualMarkedActiveDiskMonomial C₁ a)
    (Ω':SymplecticForm E' M') (μ':M'→D★) (hψ':ψ'.IsSymplectic Ω') (hμ':IsMomentMap ψ' Ω' μ')
    (hEff':∀g:G,(∀x:M',ψ'.action g x=x)→g=1) (hToric':finrank ℝ E'=4)
    (hCv':Convex ℝ (range μ')) (hConn':IsPreconnected (μ' ⁻¹' ({μ' q}:Set D★)))
    (hImage':range (actualOriginalActiveFaceMoment μ')=finiteHalfspacePolytope ν bound rows)
    (hSame:μ p=μ' q) :
    ∃ (O:Set D★)(e:PartialDiffeomorph Iₘ Iₘ' M M' ∞),
      IsOpen O ∧ μ p∈O ∧ e.source=μ ⁻¹' O ∧ e.target=μ' ⁻¹' O ∧
      (∀g:G,∀x∈e.source,ψ.action g x∈e.source ∧ e (ψ.action g x)=ψ'.action g (e x)) ∧
      (∀g:G,∀y∈e.target,ψ'.action g y∈e.target) ∧
      ∀x∈e.source,μ' (e x)=μ x ∧
        Form.pullback (E:=E) (F:=E') (e:M→M') Ω'.form x=Ω.form x := by
  have hD : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hToric
  have hD' : finrank ℝ E'=2*Fintype.card (Fin 2) := by simpa using hToric'
  exact exists_actualTwoOriginalsSameBookMarkSaturatedComparison ψ p C₀ χ₀ hMark₀ Ω μ hψ hμ
    hEff hD hCv hConn ν bound rows idx B R hR hImage hIdx hRow hAct hCover
    ψ' q C₁ χ₁ hMark₁ Ω' μ' hψ' hμ' hEff' hD' hCv' hConn' hImage' hSame

#print axioms rankTwo_oneFacet_actualOriginalSignedTubeInUnchangedMark
#print axioms rankTwo_oneFacet_twoActualOriginalSystemsSaturatedComparison
end RawActualTwoOriginalsSameBookMarkComparison
