import CannasHarness.Chapter28ActualOriginalMatchedWholeOrbitChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalLiteralBookWholeOrbitChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualLiteralFreeComplementNativeJet
open CannasHarness.Chapter28ActualOriginalMatchedWholeOrbitChart

variable {E M F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel (Fin 2)
local notation "D₁" => CircleProductModel (Fin 1)
local notation "G" => (Fin 2→Circle)
local notation "H" => (Fin 1→Circle)
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "I₁" => 𝓘(ℝ,D₁)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace (Fin 2)
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup (Fin 2)
local instance freeAtlas : ChartedSpace D₁ H := standardCircleProductChartedSpace (Fin 1)
local instance mixedAtlas (Y:Submodule ℝ E) :
    ChartedSpace (D₁×(Y×(Fin 1→ℂ))) (H×(Y×(Fin 1→ℂ))) :=
  prodChartedSpace D₁ H (Y×(Fin 1→ℂ)) (Y×(Fin 1→ℂ))

omit [FiniteDimensional ℝ E] in
theorem rankTwo_literalFreeJet_reaches_actual_orbit_tangent
    (ψ:SmoothAction D G E M) (p:M) (B:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (R:Basis (Fin 1⊕Fin 1) ℝ (Fin 2→ℝ)) (χ:ψ.stabilizer p≃*H)
    (hMark:∀a:H,(χ.symm a).val=actualMarkedActiveDiskMonomial B a) :
    let O:D→L[ℝ]E := mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1
    let D₀:D₁→L[ℝ]E := mfderiv I₁ Iₘ (fun l:H↦ψ.action (actualBookStockFreeMonomial B l) p) 1
    Injective D₀ ∧ D₀.toLinearMap.range=O.toLinearMap.range :=
  actualLiteralFreeComplement_native_injective_range ψ p B R χ hMark

theorem rankTwo_actual_literal_whole_chart_without_disk_witness
    [T2Space M] [PreconnectedSpace M] [CompactSpace M]
    (ψ:SmoothAction D G E M) (p:M) (C₀:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ))
    (χ₀:ψ.stabilizer p≃*H) (hMark₀:∀a:H,(χ₀.symm a).val=actualMarkedActiveDiskMonomial C₀ a)
    (Ω:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hm:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀x:M,ψ.action g x=x)→g=1) (hDim:finrank ℝ E=4)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set (D→L[ℝ]ℝ))))
    (ν:F→(Fin 2→ℝ)) (bound:F→ℝ) (rows:Finset F) (idx:Fin 1→F)
    (B:Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ)) (R:Basis (Fin 1⊕Fin 1) ℝ (Fin 2→ℝ))
    (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i,idx i∈rows) (hRow:∀i,R (Sum.inl i)=ν (idx i))
    (hAct:∀i,actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx) :
    ∃(Y:Submodule ℝ E),
      let W := Y×(Fin 1→ℂ)
      ∃(T:W→L[ℝ]E)(r:ℝ)(hr:0<r)(s:actualOriginalStockOpenTransverseDisk (I:=Fin 1) (Y:=Y) r→M)
        (δ:ℝ)(e:PartialDiffeomorph 𝓘(ℝ,D₁×W) Iₘ (H×W) M ∞),
        0<Form.eval₂ Ω.form p (T (actualStockMomentAxisInclude (Y:=Y) 0 1))
                           (T (actualStockMomentAxisInclude (Y:=Y) 0 Complex.I)) ∧
        HasMFDerivAt 𝓘(ℝ,W) Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr) T ∧
        0<δ ∧ e.source=univ×ˢMetric.ball (0:W) δ ∧ e (1,0)=p ∧
        range (fun l:H↦e (l,0))=ψ.orbit p ∧ ∀g:G,∀x∈e.target,ψ.action g x∈e.target := by
  have hD : finrank ℝ E=2*Fintype.card (Fin 2) := by simpa using hDim
  obtain ⟨Y,T,_χ,r,hr,s,δ,e,_hM,hPos,hJet,hδ,hSrc,hc,_hEq,hOrbit,hInv⟩ :=
    exists_actualOriginalLiteralBookWholeOrbitChart ψ p C₀ χ₀ hMark₀ Ω μ hψ hm hEff hD hCv hConn
      ν bound rows idx B R hR hImage hIdx hRow hAct hCover
  exact ⟨Y,T,r,hr,s,δ,e,hPos 0,hJet,hδ,hSrc,hc,hOrbit,hInv⟩

#print axioms rankTwo_literalFreeJet_reaches_actual_orbit_tangent
#print axioms rankTwo_actual_literal_whole_chart_without_disk_witness
end RawActualOriginalLiteralBookWholeOrbitChart
