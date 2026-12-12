import CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
import CannasHarness.Chapter28ActualBookMarkedTwoSliceTensorComparison
import CannasHarness.Chapter28ActualGaugeCorrectedMarkedChart
import CannasHarness.Chapter28ActualMarkedNativePhaseFlip

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBookMarkedMoserAnchor
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch
open CannasHarness.Chapter28ActualBookMarkedTwoSliceTensorComparison
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualMarkedHamiltonianPairing
open CannasHarness.Chapter28ActualMarkedNativePhaseFlip
open CannasHarness.Chapter28ActualSmoothNativeSliceReadout
open CannasHarness.Chapter28ActualMarkedCenterHalfSkew
open CannasHarness.Chapter28ActualGaugeCorrectedMarkedChart
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

section Bilin
variable {X M V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace V X]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The entire native bilinear form read from one literal partial chart. -/
def actualNativeChartTensorBilinear
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (η:Form E M 2) (p:X) : LinearMap.BilinForm ℝ V :=
  actualSliceAlternatingBilinReadout (Form.pullback (E:=V) (e:X→M) η p)

theorem actualNativeChartTensorBilinear_eval
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (η:Form E M 2) (p:X) (u v:V) :
    actualNativeChartTensorBilinear e η p u v=actualChartTensor e η p u v := by
  rw [actualNativeChartTensorBilinear,actualSliceAlternatingBilinReadout_eval]
  let A : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) p
  change η (e p) (A ∘ ![u,v])=η (e p) ![A u,A v]
  apply congrArg (η (e p))
  funext i
  fin_cases i <;> rfl
end Bilin

variable {J N I K M M' E F B S : Type} [Fintype J] [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ,F) ∞ M']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "T" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => T×(B×S)
local notation "V" => D×(B×S)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₜ" => 𝓘(ℝ,D)
local notation "p" => ((1,0,0):X)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D T := standardCircleProductChartedSpace J
local instance stockAngularLie : LieGroup 𝓘(ℝ,D) ∞ T := standardCircleProductLieGroup J
local instance stockMixed : ChartedSpace V X := prodChartedSpace D T (B×S) (B×S)

/-- From two actual Hamiltonian marked charts, derive all tensor
hypotheses and construct the angularly gauged original chart whose
entire ambient tensor agrees along the whole zero orbit. No input
zero-orbit tensor equality, angular tensor, or phase-flip symmetry
is needed. The moment readout and the genuine initial chart domains,
center orbit and group action are unchanged by the correction.

This is the anchor for relative Moser, not the Moser endpoint:
the two forms need not agree away from the center orbit. -/
theorem exists_actualBookMarkedMoserAnchor
    (ψ₀:SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hη₀:ψ₀.IsSymplectic η₀) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction Dɢ G F M') (η₁:SymplecticForm F M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hη₁:ψ₁.IsSymplectic η₁) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (e₀:PartialDiffeomorph Iₓ I₀ X M ∞) (e₁:PartialDiffeomorph Iₓ I₁ X M' ∞)
    (rT:T→*G) (hr:ContMDiff Iₜ Iɢ ∞ rT)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (reindex:I≃K) (normal:I→N→ℤ)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (reindex.symm k))).val=
      integerTorusHom (fun n i↦normal i n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (hAxis:∀l:T,(l,0,0)∈e₀.source∩e₁.source)
    (hSrc:∀l:T,∀x:X,x∈e₀.source→(l*x.1,x.2)∈e₀.source)
    (hEq₀:∀l:T,∀h:H,∀x∈e₀.source,e₀ (l*x.1,x.2.1,ρ h x.2.2)=ψ₀.action (rT l*h.val) (e₀ x))
    (hEq₁:∀l:T,∀h:H,∀x∈e₁.source,e₁ (l*x.1,x.2.1,ρ h x.2.2)=ψ₁.action (rT l*h.val) (e₁ x))
    (readout:B×S→Dɢ→L[ℝ]ℝ)
    (hM₀:∀x∈e₀.source,μ₀ (e₀ x)=readout x.2) (hM₁:∀x∈e₁.source,μ₁ (e₁ x)=readout x.2)
    (P:D≃ₗ[ℝ](B→ₗ[ℝ]ℝ)) (c:D→ℝ) (Q:D→S→L[ℝ]S→L[ℝ]ℝ)
    (hFree:∀z:B×S,∀u:D,
      readout z ((mfderiv Iₜ Iɢ rT (1:T):D→L[ℝ]Dɢ) u)=c u+P u z.1+Q u z.2 z.2)
    (cSlice:ℝ) (qSlice:S→L[ℝ]S→L[ℝ]ℝ)
    (hSlice:∀w:S,
      readout (0,w) (actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod normal))=
      cSlice+qSlice w w) :
    ∃e:PartialDiffeomorph Iₓ I₀ X M ∞,
      e.source=e₀.source ∧ e.target=e₀.target ∧
      (∀l:T,e (l,0,0)=e₀ (l,0,0)) ∧
      (∀l:T,∀h:H,∀x∈e.source,e (l*x.1,x.2.1,ρ h x.2.2)=ψ₀.action (rT l*h.val) (e x)) ∧
      (∀x∈e.source,μ₀ (e x)=readout x.2) ∧
      ∀l:T,∀u v:V,actualChartTensor e₁ η₁.form (l,0,0) u v=actualChartTensor e η₀.form (l,0,0) u v := by
  let ψr₀ := actualMomentRestrictedAction rT hr ψ₀
  let ψr₁ := actualMomentRestrictedAction rT hr ψ₁
  let Jₐ : D→L[ℝ]Dɢ := mfderiv Iₜ Iɢ rT (1:T)
  let μr₀ : M→D→L[ℝ]ℝ := fun x↦(μ₀ x).comp Jₐ
  let μr₁ : M'→D→L[ℝ]ℝ := fun x↦(μ₁ x).comp Jₐ
  have hμr₀ : IsMomentMap ψr₀ η₀ μr₀ := actualMomentRestrictionAlongTorus rT hr ψ₀ η₀ μ₀ hμ₀
  have hμr₁ : IsMomentMap ψr₁ η₁ μr₁ := actualMomentRestrictionAlongTorus rT hr ψ₁ η₁ μ₁ hμ₁
  have hO (w:S) : ρ (1:H) w=w := by rw [map_one]; rfl
  have hOrb₀ (l:T) : e₀ (l,0,0)=ψr₀.action l (e₀ p) := by
    have h := hEq₀ l 1 p (hAxis 1).1
    change e₀ (l,0,0)=ψ₀.action (rT l) (e₀ p)
    simpa only [hO,mul_one,Subgroup.coe_one] using h
  have hOrb₁ (l:T) : e₁ (l,0,0)=ψr₁.action l (e₁ p) := by
    have h := hEq₁ l 1 p (hAxis 1).2
    change e₁ (l,0,0)=ψ₁.action (rT l) (e₁ p)
    simpa only [hO,mul_one,Subgroup.coe_one] using h
  have hFree₀ (x:X) (hx:x∈e₀.source) (u:D) :
      μr₀ (e₀ x) u=c u+P u x.2.1+Q u x.2.2 x.2.2 :=
    (congrArg (fun f:Dɢ→L[ℝ]ℝ↦f (Jₐ u)) (hM₀ x hx)).trans (hFree x.2 u)
  have hFree₁ (x:X) (hx:x∈e₁.source) (u:D) :
      μr₁ (e₁ x) u=c u+P u x.2.1+Q u x.2.2 x.2.2 :=
    (congrArg (fun f:Dɢ→L[ℝ]ℝ↦f (Jₐ u)) (hM₁ x hx)).trans (hFree x.2 u)
  have hAng₀ := actualMarkedChart_hamiltonianPairing_at_center ψr₀ η₀ μr₀ hμr₀ e₀
    (hAxis 1).1 hOrb₀ c P Q hFree₀
  have hAng₁ := actualMarkedChart_hamiltonianPairing_at_center ψr₁ η₁ μr₁ hμr₁ e₁
    (hAxis 1).2 hOrb₁ c P Q hFree₁
  have hPhase₀ (h:H) (x:X) (hx:x∈e₀.source) :
      e₀ (x.1,x.2.1,ρ h x.2.2)=ψ₀.action h.val (e₀ x) := by
    simpa only [one_mul,map_one] using hEq₀ 1 h x hx
  have hPhase₁ (h:H) (x:X) (hx:x∈e₁.source) :
      e₁ (x.1,x.2.1,ρ h x.2.2)=ψ₁.action h.val (e₁ x) := by
    simpa only [one_mul,map_one] using hEq₁ 1 h x hx
  let ξ := actualStockPeriodExponentialJet (actualBookMarkedDiagonalPeriod normal)
  have hQ₀ (w:S) (hw:(1,0,w)∈e₀.source) : μ₀ (e₀ (1,0,w)) ξ=cSlice+qSlice w w :=
    (congrArg (fun f:Dɢ→L[ℝ]ℝ↦f ξ) (hM₀ (1,0,w) hw)).trans (hSlice w)
  have hQ₁ (w:S) (hw:(1,0,w)∈e₁.source) : μ₁ (e₁ (1,0,w)) ξ=cSlice+qSlice w w :=
    (congrArg (fun f:Dɢ→L[ℝ]ℝ↦f ξ) (hM₁ (1,0,w) hw)).trans (hSlice w)
  have hSliceMatch := actualBookMarkedTwoSliceTensor_eq ψ₀ η₀ μ₀ hμ₀ ψ₁ η₁ μ₁ hμ₁ e₀ e₁ 1 0
    (hAxis 1).1 (hAxis 1).2 H H χ χ (fun h w↦ρ h w) (fun h w↦ρ h w) Ψ reindex reindex
    normal hMark hMark hPhase hPhase (fun h w hw↦hPhase₀ h (1,0,w) hw)
    (fun h w hw↦hPhase₁ h (1,0,w) hw) cSlice cSlice qSlice qSlice hQ₀ hQ₁
    (fun w hw₀ hw₁↦(hM₀ (1,0,w) hw₀).trans (hM₁ (1,0,w) hw₁).symm)
  have hF₀ := actualMarkedChartTensor_of_original_full_character_symmetry e₀ η₀.form χ
    (fun h w↦ρ h w) Ψ hPhase (fun h↦ψ₀.action h.val)
    (fun h↦actualSmoothAction_element_contMDiff ψ₀ h.val) hPhase₀
    (fun h↦actualSmoothAction_preservesEval₂ ψ₀ η₀.form hη₀ h.val) 1 0 (hAxis 1).1
  have hF₁ := actualMarkedChartTensor_of_original_full_character_symmetry e₁ η₁.form χ
    (fun h w↦ρ h w) Ψ hPhase (fun h↦ψ₁.action h.val)
    (fun h↦actualSmoothAction_element_contMDiff ψ₁ h.val) hPhase₁
    (fun h↦actualSmoothAction_preservesEval₂ ψ₁ η₁.form hη₁ h.val) 1 0 (hAxis 1).2
  let ω₀ := actualNativeChartTensorBilinear e₀ η₀.form p
  let ω₁ := actualNativeChartTensorBilinear e₁ η₁.form p
  have hB₀ : ∀u v:V,ω₀ u v=actualChartTensor e₀ η₀.form p u v :=
    actualNativeChartTensorBilinear_eval e₀ η₀.form p
  have hB₁ : ∀u v:V,ω₁ u v=actualChartTensor e₁ η₁.form p u v :=
    actualNativeChartTensorBilinear_eval e₁ η₁.form p
  exact exists_actualGaugeCorrectedMarkedChart e₀ e₁ η₀.form η₁.form ρ
    (fun l h↦ψ₀.action (rT l*h.val)) (fun l h↦ψ₁.action (rT l*h.val))
    hAxis hSrc hEq₀ hEq₁
    (fun l↦actualSmoothAction_element_contMDiff ψ₀ (rT l*(1:H).val))
    (fun l↦actualSmoothAction_element_contMDiff ψ₁ (rT l*(1:H).val))
    (fun l↦actualSmoothAction_preservesEval₂ ψ₀ η₀.form hη₀ (rT l*(1:H).val))
    (fun l↦actualSmoothAction_preservesEval₂ ψ₁ η₁.form hη₁ (rT l*(1:H).val))
    μ₀ readout hM₀ ω₀ ω₁ P hB₀ hB₁
    (fun u v↦(hB₀ (centerAngle u) v).trans (hAng₀ u v))
    (fun u v↦(hB₁ (centerAngle u) v).trans (hAng₁ u v))
    (fun u v↦(hB₀ (centerSlice u) (centerSlice v)).trans
      ((hSliceMatch u v).trans (hB₁ (centerSlice u) (centerSlice v)).symm))
    (fun u v↦(hB₀ (centerFlip u) (centerFlip v)).trans ((hF₀ u v).trans (hB₀ u v).symm))
    (fun u v↦(hB₁ (centerFlip u) (centerFlip v)).trans ((hF₁ u v).trans (hB₁ u v).symm))

end CannasHarness.Chapter28ActualBookMarkedMoserAnchor
