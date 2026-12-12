import CannasHarness.Chapter28ActualBookSignedMomentQuadratics
import CannasHarness.Chapter28ActualNativeComparisonWholeCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBookNativeComparisonFromSignedColumns
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookSignedMomentQuadratics
open CannasHarness.Chapter28ActualBookMarkedMoserAnchor
open CannasHarness.Chapter28ActualNativeComparisonWholeCenter

variable {J N I K M M' E F S : Type} [Fintype J] [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ,F) ∞ M']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "T" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Bᵣ" => (J→ℝ)
local notation "X" => (T×(Bᵣ×S))
local notation "V" => (D×(Bᵣ×S))
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₜ" => 𝓘(ℝ,D)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D T := standardCircleProductChartedSpace J
local instance stockMixed : ChartedSpace V X := prodChartedSpace D T (Bᵣ×S) (Bᵣ×S)

/-- The actual native marked comparison from only the genuine
initial equivariant charts and their literal signed angular and
active moment columns. The common native pullback covector, actual
free dual equivalence and slice quadratic are constructed
internally from the marked period lattice. The actual comparison
is symplectic on the full tangent spaces of the center orbit;
a relative Moser flow is still necessary away from the center. -/
theorem exists_actualBookNativeComparison_from_signedColumns
    (ψ₀:SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hη₀:ψ₀.IsSymplectic η₀) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction Dɢ G F M') (η₁:SymplecticForm F M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hη₁:ψ₁.IsSymplectic η₁) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (e₀:PartialDiffeomorph Iₓ I₀ X M ∞) (e₁:PartialDiffeomorph Iₓ I₁ X M' ∞)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (reindex:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (reindex.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (hAxis:∀l:T,(l,0,0)∈e₀.source∩e₁.source)
    (hSrc₀:∀l:T,∀h:H,∀x:X,x∈e₀.source→(l*x.1,x.2.1,ρ h x.2.2)∈e₀.source)
    (hSrc₁:∀l:T,∀h:H,∀x:X,x∈e₁.source→(l*x.1,x.2.1,ρ h x.2.2)∈e₁.source)
    (hEq₀:∀l:T,∀h:H,∀x∈e₀.source,e₀ (l*x.1,x.2.1,ρ h x.2.2)=
      ψ₀.action (actualBookStockFreeMonomial B l*h.val) (e₀ x))
    (hEq₁:∀l:T,∀h:H,∀x∈e₁.source,e₁ (l*x.1,x.2.1,ρ h x.2.2)=
      ψ₁.action (actualBookStockFreeMonomial B l*h.val) (e₁ x))
    (hCenter:μ₀ (e₀ (1,0,0))=μ₁ (e₁ (1,0,0))) (γ:ℝ)
    (hFree₀:∀x∈e₀.source,∀j:J,
      μ₀ (e₀ x) (actualStockPeriodExponentialJet (R (Sum.inr j)))=
        μ₀ (e₀ (1,0,0)) (actualStockPeriodExponentialJet (R (Sum.inr j)))+x.2.1 j)
    (hFree₁:∀x∈e₁.source,∀j:J,
      μ₁ (e₁ x) (actualStockPeriodExponentialJet (R (Sum.inr j)))=
        μ₁ (e₁ (1,0,0)) (actualStockPeriodExponentialJet (R (Sum.inr j)))+x.2.1 j)
    (hAct₀:∀x∈e₀.source,∀i:I,
      μ₀ (e₀ x) (actualStockPeriodExponentialJet (R (Sum.inl i)))=
        μ₀ (e₀ (1,0,0)) (actualStockPeriodExponentialJet (R (Sum.inl i)))-
          γ*Complex.normSq (Ψ x.2.2 (reindex i)))
    (hAct₁:∀x∈e₁.source,∀i:I,
      μ₁ (e₁ x) (actualStockPeriodExponentialJet (R (Sum.inl i)))=
        μ₁ (e₁ (1,0,0)) (actualStockPeriodExponentialJet (R (Sum.inl i)))-
          γ*Complex.normSq (Ψ x.2.2 (reindex i))) :
    ∃ (e:PartialDiffeomorph Iₓ I₀ X M ∞) (C:PartialDiffeomorph I₀ I₁ M M' ∞),
      e.source=e₀.source ∧ e.target=e₀.target ∧ C=actualNativeComparedCharts e e₁ ∧
      (∀x∈C.source,μ₁ (C x)=μ₀ x) ∧
      (∀l:T,∀h:H,∀x∈C.source,
        let g := actualBookStockFreeMonomial B l*h.val
        ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x)) ∧
      ∀l:T,e₀ (l,0,0)∈C.source ∧ C (e₀ (l,0,0))=e₁ (l,0,0) ∧
        Form.pullback (E:=E) (F:=F) (C:M→M') η₁.form (e₀ (l,0,0))=η₀.form (e₀ (l,0,0)) := by
  let c := μ₀ (e₀ (1,0,0))
  let b₀ : Bᵣ×S→Dɢ→L[ℝ]ℝ := fun z↦actualBookMarkedNativeMomentRead R c z.1
    (fun i↦-(γ*Complex.normSq (Ψ z.2 (reindex i))))
  have hR₀ (x:X) (hx:x∈e₀.source) : μ₀ (e₀ x)=b₀ x.2 := by
    apply actualBookMarkedNativeMomentRead_unique
    · intro i
      rw [actualBookMarkedNativeBasis_apply]
      exact (hAct₀ x hx i).trans (sub_eq_add_neg _ _)
    · intro j
      rw [actualBookMarkedNativeBasis_apply]
      exact hFree₀ x hx j
  have hR₁ (x:X) (hx:x∈e₁.source) : μ₁ (e₁ x)=b₀ x.2 := by
    apply actualBookMarkedNativeMomentRead_unique
    · intro i
      rw [actualBookMarkedNativeBasis_apply]
      have h := hAct₁ x hx i
      rw [←hCenter,sub_eq_add_neg] at h
      exact h
    · intro j
      rw [actualBookMarkedNativeBasis_apply]
      exact (hFree₁ x hx j).trans (congrArg
        (fun z:Dɢ→L[ℝ]ℝ↦z (actualStockPeriodExponentialJet (R (Sum.inr j)))+x.2.1 j) hCenter.symm)
  let A := actualBookStockFreeMonomial B
  let dA : D→L[ℝ]Dɢ := mfderiv Iₜ Iɢ (A:T→G) (1:T)
  let P : D≃ₗ[ℝ](Bᵣ→ₗ[ℝ]ℝ) := actualBookStockFreePairing
  let q : S→L[ℝ]S→L[ℝ]ℝ := actualBookSignedAllWeightBilinear Ψ reindex γ
  let ξ := actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod (fun i:I↦B (Sum.inl i)))
  have hFree (z:Bᵣ×S) (u:D) : b₀ z (dA u)=c (dA u)+P u z.1+(0:S→L[ℝ]S→L[ℝ]ℝ) z.2 z.2 := by
    have h := actualBookMarkedNativeMomentRead_free B R hR c z.1
      (fun i↦-(γ*Complex.normSq (Ψ z.2 (reindex i)))) u
    change b₀ z (dA u)=c (dA u)+P u z.1 at h
    simpa only [zero_apply,add_zero] using h
  have hSlice (w:S) : b₀ (0,w) ξ=c ξ+q w w :=
    actualBookMarkedNativeMomentRead_slice B R hR c 0 Ψ reindex γ w
  have hOne (w:S) : ρ (1:H) w=w := by rw [map_one]; rfl
  have hSrc (l:T) (x:X) (hx:x∈e₀.source) : (l*x.1,x.2)∈e₀.source := by
    simpa only [hOne] using hSrc₀ l 1 x hx
  obtain ⟨e,hs,ht,hZ,hE,hM,hPair⟩ := exists_actualBookMarkedMoserAnchor
    ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁ e₀ e₁ A (actualBookStockFreeMonomial_smooth B)
    H χ ρ Ψ reindex (fun i↦B (Sum.inl i)) hMark hPhase hAxis hSrc hEq₀ hEq₁
    b₀ hR₀ hR₁ P (fun u↦c (dA u)) (fun _↦0) hFree (c ξ) q hSlice
  let C := actualNativeComparedCharts e e₁
  refine ⟨e,C,hs,ht,rfl,?_,?_,?_⟩
  · apply actualNativeComparedCharts_common_moment e e₁ μ₀ μ₁
    intro x hx
    exact (hM x hx.1).trans (hR₁ x hx.2).symm
  · intro l h
    apply actualNativeComparedCharts_equivariant e e₁ (fun x↦(l*x.1,x.2.1,ρ h x.2.2))
    · intro x hx
      rw [hs] at hx ⊢
      exact hSrc₀ l h x hx
    · exact hSrc₁ l h
    · exact hE l h
    · exact hEq₁ l h
  · intro l
    let x : X := (l,0,0)
    have h0 : x∈e.source := hs.symm ▸ (hAxis l).1
    have h1 : x∈e₁.source := (hAxis l).2
    have ha := actualNativeComparedCharts_on_common e e₁ x h0 h1
    have hf := actualNativeComparedCharts_pullback_eq_at e e₁ η₀.form η₁.form x h0 h1 (hPair l)
    have he : e x=e₀ x := hZ l
    rw [he] at ha hf
    exact ⟨ha.1,ha.2,hf⟩

end CannasHarness.Chapter28ActualBookNativeComparisonFromSignedColumns
