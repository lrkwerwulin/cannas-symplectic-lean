import CannasHarness.Chapter28ActualNativeStockCenterGauge
import CannasHarness.Chapter28ActualMarkedCenterHalfSkew

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeStockHalfSkewCorrection
open CannasHarness.Chapter28ActualNativeStockCenterGauge
open CannasHarness.Chapter28ActualMarkedCenterHalfSkew
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K B S : Type} [Fintype K]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "X" => (T×(B×S))
local notation "V" => (D×(B×S))
local notation "Iₓ" => 𝓘(ℝ,V)
local instance stockCharts : ChartedSpace D T := standardCircleProductChartedSpace K
local instance stockProductChart : ChartedSpace V X := prodChartedSpace D T (B×S) (B×S)

/-- Actual smooth stock gauge with the uniquely prescribed
half-skew linear angular slope. Both moment coordinate variables
remain in their original carriers. -/
def actualNativeStockHalfSkewCorrection
    (ω₀ ω₁ : LinearMap.BilinForm ℝ V) (P : D≃ₗ[ℝ](B→ₗ[ℝ]ℝ)) :
    Diffeomorph Iₓ Iₓ X X ∞ :=
  let s : B→ₗ[ℝ]D := centerHalfSlope P (centerResidual ω₀ ω₁)
  let a : B→L[ℝ]D := s.toContinuousLinearMap
  actualNativeStockCenterGauge (K:=K) (S:=S) a

/-- Native, not just linear, realization of the center correction.
Its full true native differential pulls back the first original
tangent tensor to the second, and the actual smooth gauge fixes
the center orbit and the two moment coordinates. This is a
zero-orbit anchor, not full equality off the orbit. -/
theorem actualNativeStockHalfSkew_corrects_identityTensor
    (ω₀ ω₁ : LinearMap.BilinForm ℝ V) (P : D≃ₗ[ℝ](B→ₗ[ℝ]ℝ))
    (h₀:ω₀.IsAlt) (h₁:ω₁.IsAlt)
    (hPair₀ : ∀a:D,∀v:V,ω₀ (centerAngle a) v=P a v.2.1)
    (hPair₁ : ∀a:D,∀v:V,ω₁ (centerAngle a) v=P a v.2.1)
    (hSlice : ∀v w:S,ω₀ (centerSlice v) (centerSlice w)=ω₁ (centerSlice v) (centerSlice w))
    (hFlip₀ : ∀v w:V,ω₀ (centerFlip v) (centerFlip w)=ω₀ v w)
    (hFlip₁ : ∀v w:V,ω₁ (centerFlip v) (centerFlip w)=ω₁ v w) :
    let C := actualNativeStockHalfSkewCorrection ω₀ ω₁ P
    (∀g:T,C (g,0,0)=(g,0,0)) ∧
    (∀p:X,(C p).2=p.2) ∧
    (∀ ℓ:T,∀θ:S→S,∀p:X,C (ℓ*p.1,p.2.1,θ p.2.2)=(ℓ*(C p).1,(C p).2.1,θ (C p).2.2)) ∧
    (∀v w:V,
      let d : V→L[ℝ]V := mfderiv Iₓ Iₓ (C:X→X) (1,0,0)
      ω₀ (d v) (d w)=ω₁ v w) := by
  let a := centerHalfSlope P (centerResidual ω₀ ω₁)
  let C := actualNativeStockHalfSkewCorrection ω₀ ω₁ P
  refine ⟨actualNativeStockCenterGauge_center (S:=S) (a.toContinuousLinearMap),fun _↦rfl,
    actualNativeStockCenterGauge_commutes a.toContinuousLinearMap,?_⟩
  intro v w
  let d : V→L[ℝ]V := mfderiv Iₓ Iₓ (C:X→X) (1,0,0)
  have hd (z:V) : d z = actualCenterHalfShear a z :=
    actualNativeStockCenterGauge_derivative a.toContinuousLinearMap z
  change ω₀ (d v) (d w)=ω₁ v w
  rw [hd,hd]
  exact actualCenterHalfShear_pulls_two_tensors ω₀ ω₁ h₀ h₁ P hPair₀ hPair₁ hSlice hFlip₀ hFlip₁ v w

end CannasHarness.Chapter28ActualNativeStockHalfSkewCorrection

