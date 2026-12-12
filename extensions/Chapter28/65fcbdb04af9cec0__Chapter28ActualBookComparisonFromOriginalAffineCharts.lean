import CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
import CannasHarness.Chapter28ActualBookNativeComparisonFromSignedColumns

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookNativeComparisonFromSignedColumns
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart

variable {J N I K E M S Y : Type} [Fintype J] [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "T" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Bᵣ" => (J→ℝ)
local notation "Xᵧ" => (T×(Y×S))
local notation "Vᵧ" => (D×(Y×S))
local notation "Iᵧ" => 𝓘(ℝ,Vᵧ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D T := standardCircleProductChartedSpace J
local instance stockMixed (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ChartedSpace (D×(V×S)) (T×(V×S)) := prodChartedSpace D T (V×S) (V×S)

/-- Raw native affine data in the actual marked stock model.
In particular the free components of the smooth tail are allowed
to vary and are not asserted zero on the original chart. -/
structure ActualStockMixedAffineChart
    (Y:Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S))
    (Ψ:S≃L[ℝ](K→ℂ)) (κ:I→K) (γ:ℝ)
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ) where
  nativeChart : PartialDiffeomorph 𝓘(ℝ,D×(Y×S)) Iₘ (T×(Y×S)) M ∞
  coframe : Y≃L[ℝ]Bᵣ
  lin : Y→L[ℝ](Dɢ→L[ℝ]ℝ)
  tail : S→Dɢ→L[ℝ]ℝ
  tail_smooth : ContDiff ℝ ∞ tail
  tail_zero : tail 0=0
  axis : ∀l:T,(l,0,0)∈nativeChart.source
  stable : ∀l:T,∀h:H,∀x:(T×(Y×S)),x∈nativeChart.source→
    (l*x.1,x.2.1,ρ h x.2.2)∈nativeChart.source
  equivariant : ∀l:T,∀h:H,∀x∈nativeChart.source,
    nativeChart (l*x.1,x.2.1,ρ h x.2.2)=ψ.action (actualBookStockFreeMonomial B l*h.val) (nativeChart x)
  affine : ∀x∈nativeChart.source,μ (nativeChart x)=μ (nativeChart (1,0,0))+lin x.2.1+tail x.2.2
  linear_free : ∀y:Y,∀j:J,lin y (actualStockPeriodExponentialJet (R (Sum.inr j)))=coframe y j
  linear_active : ∀y:Y,∀i:I,lin y (actualStockPeriodExponentialJet (R (Sum.inl i)))=0
  tail_active : ∀w:S,∀i:I,tail w (actualStockPeriodExponentialJet (R (Sum.inl i)))=
    -(γ*Complex.normSq (Ψ w (κ i)))

variable {M' E' Y' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ S]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E') ∞ M']
local notation "Iₙ" => 𝓘(ℝ,E')

/-- From the two actual original affine charts, construct the
true native original comparison, with the exact common moment
and equivariance on its open source and the full symplectic
pullback at all center points. This handles nonlinear free
corrections and is strictly before relative Moser time one. -/
theorem exists_actualBookNativeComparison_from_originalAffineCharts
    (ψ₀:SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hη₀:ψ₀.IsSymplectic η₀) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction Dɢ G E' M') (η₁:SymplecticForm E' M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hη₁:ψ₁.IsSymplectic η₁) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (γ:ℝ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (C₀:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ₀ μ₀)
    (C₁:ActualStockMixedAffineChart Y' B R H ρ Ψ κ γ ψ₁ μ₁)
    (hCenter:μ₀ (C₀.nativeChart (1,0,0))=μ₁ (C₁.nativeChart (1,0,0))) :
    ∃ C:PartialDiffeomorph Iₘ Iₙ M M' ∞,
      (∀x∈C.source,μ₁ (C x)=μ₀ x) ∧
      (∀l:T,∀h:H,∀x∈C.source,
        let g := actualBookStockFreeMonomial B l*h.val
        ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x)) ∧
      ∀l:T,C₀.nativeChart (l,0,0)∈C.source ∧ C (C₀.nativeChart (l,0,0))=C₁.nativeChart (l,0,0) ∧
        Form.pullback (E:=E) (F:=E') (C:M→M') η₁.form (C₀.nativeChart (l,0,0))=
          η₀.form (C₀.nativeChart (l,0,0)) := by
  let A := actualBookStockFreeMonomial B
  let f : J→Dɢ := fun j↦actualStockPeriodExponentialJet (R (Sum.inr j))
  let a : I→Dɢ := fun i↦actualStockPeriodExponentialJet (R (Sum.inl i))
  obtain ⟨e₀,_,hAxis₀,hAct₀,hF₀,hA₀⟩ := exists_actualNativeOriginalSignedChart_of_affine ψ₀ η₀ μ₀ hμ₀
    C₀.nativeChart A H ρ C₀.coframe Ψ κ C₀.lin C₀.tail C₀.tail_smooth C₀.tail_zero
    (μ₀ (C₀.nativeChart (1,0,0))) f a γ C₀.axis C₀.stable C₀.equivariant C₀.affine
    C₀.linear_free C₀.linear_active C₀.tail_active
  obtain ⟨e₁,_,hAxis₁,hAct₁,hF₁,hA₁⟩ := exists_actualNativeOriginalSignedChart_of_affine ψ₁ η₁ μ₁ hμ₁
    C₁.nativeChart A H ρ C₁.coframe Ψ κ C₁.lin C₁.tail C₁.tail_smooth C₁.tail_zero
    (μ₁ (C₁.nativeChart (1,0,0))) f a γ C₁.axis C₁.stable C₁.equivariant C₁.affine
    C₁.linear_free C₁.linear_active C₁.tail_active
  have hC : μ₀ (e₀ (1,0,0))=μ₁ (e₁ (1,0,0)) := by
    rw [(hAxis₀ 1).2,(hAxis₁ 1).2]
    exact hCenter
  obtain ⟨e,C,_,_,_,hM,hEq,hZ⟩ := exists_actualBookNativeComparison_from_signedColumns
    ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁ e₀ e₁ H χ ρ Ψ κ B R hR hMark hPhase
    (fun l↦⟨(hAxis₀ l).1,(hAxis₁ l).1⟩)
    (fun l h x hx↦(hAct₀ l h x hx).1) (fun l h x hx↦(hAct₁ l h x hx).1)
    (fun l h x hx↦(hAct₀ l h x hx).2) (fun l h x hx↦(hAct₁ l h x hx).2)
    hC γ
    (fun x hx j↦by rw [(hAxis₀ 1).2]; exact hF₀ x hx j)
    (fun x hx j↦by rw [(hAxis₁ 1).2]; exact hF₁ x hx j)
    (fun x hx i↦by rw [(hAxis₀ 1).2]; exact hA₀ x hx i)
    (fun x hx i↦by rw [(hAxis₁ 1).2]; exact hA₁ x hx i)
  refine ⟨C,hM,hEq,?_⟩
  intro l
  have hz := hZ l
  rw [(hAxis₀ l).2,(hAxis₁ l).2] at hz
  exact hz

end CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
