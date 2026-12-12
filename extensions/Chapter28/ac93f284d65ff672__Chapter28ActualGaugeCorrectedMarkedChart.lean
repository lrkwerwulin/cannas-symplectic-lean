import CannasHarness.Chapter28ActualNativeChartPrecomposition
import CannasHarness.Chapter28ActualNativeStockHalfSkewCorrection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualGaugeCorrectedMarkedChart
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualNativeChartPrecomposition
open CannasHarness.Chapter28ActualNativeStockCenterGauge
open CannasHarness.Chapter28ActualNativeStockHalfSkewCorrection
open CannasHarness.Chapter28ActualMarkedCenterHalfSkew
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K B S E F M N H Dₘ : Type} [Fintype K]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [Group H]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "X" => (T×(B×S))
local notation "V" => (D×(B×S))
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₙ" => 𝓘(ℝ,F)
local instance stockCharts : ChartedSpace D T := standardCircleProductChartedSpace K
local instance stockLie : LieGroup 𝓘(ℝ,D) ∞ T := standardCircleProductLieGroup K
local instance stockProductChart : ChartedSpace V X := prodChartedSpace D T (B×S) (B×S)

/-- With the true existing marked charts, exact angular contractions,
slice agreement and the signed phase condition, construct the
corrected actual original chart that feeds the relative Moser step.
Its entire ambient zero-orbit tensor now agrees with the other true
chart. The open source and target, native action and literal moment
readout are preserved, not replaced by separate comparison data.
The supplied bilinear forms are readouts of the literal native
tensors at the same identity point. No equality away from the
center orbit or construction of both initial charts is assumed done. -/
theorem exists_actualGaugeCorrectedMarkedChart
    (e₀ : PartialDiffeomorph Iₓ Iₘ X M ∞) (e₁ : PartialDiffeomorph Iₓ Iₙ X N ∞)
    (η₀ : Form E M 2) (η₁ : Form F N 2)
    (ρ : H→*(S≃L[ℝ]S)) (a₀ : T→H→M→M) (a₁ : T→H→N→N)
    (hAxis : ∀ t:T,(t,0,0)∈e₀.source∩e₁.source)
    (hSrc : ∀l:T,∀x:X,x∈e₀.source→(l*x.1,x.2)∈e₀.source)
    (hEq₀ : ∀l:T,∀h:H,∀x∈e₀.source,e₀ (l*x.1,x.2.1,ρ h x.2.2)=a₀ l h (e₀ x))
    (hEq₁ : ∀l:T,∀h:H,∀x∈e₁.source,e₁ (l*x.1,x.2.1,ρ h x.2.2)=a₁ l h (e₁ x))
    (ha₀ : ∀l,ContMDiff Iₘ Iₘ ∞ (a₀ l 1)) (ha₁ : ∀l,ContMDiff Iₙ Iₙ ∞ (a₁ l 1))
    (hInv₀ : ∀l (x:M) (u v:E),let A : E→L[ℝ]E := mfderiv Iₘ Iₘ (a₀ l 1) x
      Form.eval₂ η₀ (a₀ l 1 x) (A u) (A v)=Form.eval₂ η₀ x u v)
    (hInv₁ : ∀l (x:N) (u v:F),let A : F→L[ℝ]F := mfderiv Iₙ Iₙ (a₁ l 1) x
      Form.eval₂ η₁ (a₁ l 1 x) (A u) (A v)=Form.eval₂ η₁ x u v)
    (m : M→Dₘ) (mRead : B×S→Dₘ)
    (hM : ∀x∈e₀.source,m (e₀ x)=mRead x.2)
    (ω₀ ω₁ : LinearMap.BilinForm ℝ V) (P : D≃ₗ[ℝ](B→ₗ[ℝ]ℝ))
    (hB₀ : ∀u v:V,ω₀ u v=actualChartTensor e₀ η₀ (1,0,0) u v)
    (hB₁ : ∀u v:V,ω₁ u v=actualChartTensor e₁ η₁ (1,0,0) u v)
    (hPair₀ : ∀a:D,∀v:V,ω₀ (centerAngle a) v=P a v.2.1)
    (hPair₁ : ∀a:D,∀v:V,ω₁ (centerAngle a) v=P a v.2.1)
    (hSlice : ∀v w:S,ω₀ (centerSlice v) (centerSlice w)=ω₁ (centerSlice v) (centerSlice w))
    (hFlip₀ : ∀v w:V,ω₀ (centerFlip v) (centerFlip w)=ω₀ v w)
    (hFlip₁ : ∀v w:V,ω₁ (centerFlip v) (centerFlip w)=ω₁ v w) :
    ∃ e : PartialDiffeomorph Iₓ Iₘ X M ∞,
      e.source=e₀.source ∧ e.target=e₀.target ∧
      (∀l:T,e (l,0,0)=e₀ (l,0,0)) ∧
      (∀l:T,∀h:H,∀x∈e.source,e (l*x.1,x.2.1,ρ h x.2.2)=a₀ l h (e x)) ∧
      (∀x∈e.source,m (e x)=mRead x.2) ∧
      ∀l:T,∀u v:V,actualChartTensor e₁ η₁ (l,0,0) u v=actualChartTensor e η₀ (l,0,0) u v := by
  let p : X := (1,0,0)
  have hAlt₀ : ω₀.IsAlt := by
    intro v
    rw [hB₀]
    let A : V→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) p
    change (η₀ (e₀ p)) ![A v,A v]=0
    exact (η₀ (e₀ p)).map_eq_zero_of_eq ![A v,A v] (i:=0) (j:=1) rfl (by decide)
  have hAlt₁ : ω₁.IsAlt := by
    intro v
    rw [hB₁]
    let A : V→L[ℝ]F := mfderiv Iₓ Iₙ (e₁:X→N) p
    change (η₁ (e₁ p)) ![A v,A v]=0
    exact (η₁ (e₁ p)).map_eq_zero_of_eq ![A v,A v] (i:=0) (j:=1) rfl (by decide)
  let g := centerHalfSlope P (centerResidual ω₀ ω₁)
  let C := actualNativeStockHalfSkewCorrection ω₀ ω₁ P
  have hC := actualNativeStockHalfSkew_corrects_identityTensor ω₀ ω₁ P hAlt₀ hAlt₁
    hPair₀ hPair₁ hSlice hFlip₀ hFlip₁
  let e := actualNativeChartPrecompose C e₀
  have hs : e.source=e₀.source := by
    change (actualNativeChartPrecompose C e₀).source=_
    rw [actualNativeChartPrecompose_source]
    ext x
    exact actualNativeStockCenterGauge_mem_iff g.toContinuousLinearMap e₀.source hSrc x
  have ht : e.target=e₀.target := actualNativeChartPrecompose_target C e₀
  have hZ (l:T) : e (l,0,0)=e₀ (l,0,0) := congrArg (e₀:X→M) (hC.1 l)
  have hE (l:T) (h:H) (x:X) (hx:x∈e.source) :
      e (l*x.1,x.2.1,ρ h x.2.2)=a₀ l h (e x) := by
    change e₀ (C (l*x.1,x.2.1,ρ h x.2.2))=a₀ l h (e₀ (C x))
    rw [hC.2.2.1 l (ρ h) x]
    have hx' : x∈(actualNativeChartPrecompose C e₀).source := hx
    rw [actualNativeChartPrecompose_source] at hx'
    exact hEq₀ l h (C x) hx'
  have hRead (x:X) (hx:x∈e.source) : m (e x)=mRead x.2 := by
    change m (e₀ (C x))=_
    have hx' : x∈(actualNativeChartPrecompose C e₀).source := hx
    rw [actualNativeChartPrecompose_source] at hx'
    exact (hM (C x) hx').trans
      (congrArg mRead (hC.2.1 x))
  have hOne (x:S) : ρ 1 x=x := by rw [map_one]; rfl
  have hEₚ (l:T) (x:X) (hx:x∈e.source) :
      e (l*x.1,x.2)=a₀ l 1 (e x) := by
    have h := hE l 1 x hx
    rw [hOne] at h
    exact h
  have hE₁ₚ (l:T) (x:X) (hx:x∈e₁.source) :
      e₁ (l*x.1,x.2)=a₁ l 1 (e₁ x) := by
    have h := hEq₁ l 1 x hx
    rw [hOne] at h
    exact h
  have hd (u v:V) : actualChartTensor e₁ η₁ p u v=actualChartTensor e η₀ p u v := by
    have hz : C p=p := hC.1 1
    have hp : C p∈e₀.source := hz.symm ▸ (hAxis 1).1
    let d : V→L[ℝ]V := mfderiv Iₓ Iₓ (C:X→X) p
    have h := actualNativeChartPrecompose_tensor C e₀ η₀ p hp u v
    change actualChartTensor e η₀ p u v=actualChartTensor e₀ η₀ (C p) (d u) (d v) at h
    rw [hz,←hB₀] at h
    exact ((h.trans (hC.2.2.2 u v)).trans (hB₁ u v)).symm
  have hAxis' (l:T) : (l,0,0)∈e.source∩e₁.source := hs.symm ▸ hAxis l
  exact ⟨e,hs,ht,hZ,hE,hRead,actualMarkedWholeOrbitTensor_of_identityCenter
    e e₁ η₀ η₁ (fun l↦a₀ l 1) (fun l↦a₁ l 1) ha₀ ha₁ hAxis' hEₚ hE₁ₚ hInv₀ hInv₁ hd⟩

end CannasHarness.Chapter28ActualGaugeCorrectedMarkedChart

