import CannasHarness.Chapter28ActualStockAffineConeLift
import CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
import CannasHarness.Chapter28ActualCompactMomentSaturation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockSaturatedMomentCone
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
open CannasHarness.Chapter28ActualStockAffineConeLift
open CannasHarness.Chapter28ActualCompactMomentSaturation

variable {N I J K E M S Y:Type} [Fintype N] [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "X" => L×(Y×S)
local notation "Bᵣ" => (D→L[ℝ]ℝ)
local notation "vₐ" => (fun (R:Basis (I⊕J) ℝ (N→ℝ)) (i:I)↦actualStockPeriodExponentialJet (R (Sum.inl i)))
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (CircleProductModel J×(Y×S)) X :=
  prodChartedSpace (CircleProductModel J) L (Y×S) (Y×S)

omit [Fintype K] in
/-- The original moment image itself, not just the local chart image,
has exactly the marked signed moment cone germ around its attained
center. Compactness and the true preconnected center fiber justify
the saturation. The opposite direction constructs actual representatives
using the continuous complex-square-root section and removes the actual
free nonlinear tail. No moment-image cone or supplied lift is assumed. -/
theorem exists_actualStockSaturatedMomentCone
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M)
    (μ:M→Bᵣ) (hμ:IsMomentMap ψ η μ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S))
    (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (hγ:0<γ)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (hConn:IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set Bᵣ))) :
    let c := μ (C.nativeChart (1,0,0))
    ∃ U:Set Bᵣ,IsOpen U ∧ (0:Bᵣ)∈U ∧
      (∀u∈U,c+u∈range μ ↔ ∀i:I,u (vₐ R i)≤0) ∧
      ∀u∈U, (∀i:I,u (vₐ R i)≤0) → ∃ x∈C.nativeChart.source,μ (C.nativeChart x)=c+u := by
  let c := μ (C.nativeChart (1,0,0))
  have hFiber : μ ⁻¹' ({c}:Set Bᵣ)⊆C.nativeChart.target := by
    unfold c
    rw [actualStockAffineChart_wholeCenterFiber ψ η μ hμ H χ ρ Ψ κ B R hR hMark γ hγ.ne' hPhase C hConn]
    rintro _ ⟨l,rfl⟩
    exact C.nativeChart.map_source (C.axis l)
  obtain ⟨A,hA,hc,hApre⟩ := exists_actualMomentSaturatedOpenNeighborhood μ hμ.smooth.continuous
    C.nativeChart.target C.nativeChart.open_target c hFiber
  let q : Bᵣ→X := fun u↦(1,actualStockAffineConeLift R Ψ κ C.coframe C.tail γ u)
  have hQ : Continuous q := continuous_const.prodMk
    (actualStockAffineConeLift_continuous R Ψ κ C.coframe C.tail γ C.tail_smooth.continuous)
  have hQ0 : q 0∈C.nativeChart.source := by
    change (1,actualStockAffineConeLift R Ψ κ C.coframe C.tail γ 0)∈C.nativeChart.source
    rw [actualStockAffineConeLift_zero R Ψ κ C.coframe C.tail γ C.tail_zero]
    exact C.axis 1
  let U : Set Bᵣ := (fun x:Bᵣ↦c+x) ⁻¹' A ∩ q ⁻¹' C.nativeChart.source
  have hU : IsOpen U :=
    (hA.preimage (continuous_const.add continuous_id)).inter (C.nativeChart.open_source.preimage hQ)
  have h0 : (0:Bᵣ)∈U := ⟨by change c+0∈A; rwa [add_zero],hQ0⟩
  have lift (u:Bᵣ) (hu:u∈U) (ha:∀i:I,u (vₐ R i)≤0) :
      μ (C.nativeChart (q u))=c+u :=
    actualStockAffineConeLift_value ψ μ H ρ Ψ κ B R γ hγ C u ha hu.2
  refine ⟨U,hU,h0,?_,fun u hu ha↦⟨q u,hu.2,lift u hu ha⟩⟩
  intro u hu
  constructor
  · rintro ⟨p,hp⟩ i
    have hpA : μ p∈A := hp.symm ▸ hu.1
    have hpT : p∈C.nativeChart.target := hApre hpA
    let x := C.nativeChart.symm p
    have hx : x∈C.nativeChart.source := C.nativeChart.map_target hpT
    have hp' : C.nativeChart x=p := C.nativeChart.right_inv hpT
    have he := C.affine x hx
    have hc' : c+u=c+C.lin x.2.1+C.tail x.2.2 := hp.symm.trans ((congrArg μ hp').symm.trans he)
    have h := congrArg (fun q:Bᵣ↦q (vₐ R i)) hc'
    change c (vₐ R i)+u (vₐ R i)=c (vₐ R i)+C.lin x.2.1 (vₐ R i)+C.tail x.2.2 (vₐ R i) at h
    rw [C.linear_active,C.tail_active,add_zero] at h
    have hm : 0≤γ*Complex.normSq (Ψ x.2.2 (κ i)) := mul_nonneg hγ.le (Complex.normSq_nonneg _)
    linarith only [h,hm]
  · intro ha
    exact ⟨C.nativeChart (q u),lift u hu ha⟩

#print axioms exists_actualStockSaturatedMomentCone
end CannasHarness.Chapter28ActualStockSaturatedMomentCone
