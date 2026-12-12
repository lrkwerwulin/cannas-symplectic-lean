import CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeSignedAffineShear
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualSignedChartAffineEntry

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- The fixed free period coordinates of the same original Lie
algebra covector, not a new choice of the angular pairing. -/
def actualStockFreeMomentRead (R:Basis (I⊕J) ℝ (N→ℝ)) : V→L[ℝ]F :=
  ContinuousLinearMap.pi fun j↦ContinuousLinearMap.apply ℝ ℝ
    (actualStockPeriodExponentialJet (R (Sum.inr j)))

omit [Fintype I] [Fintype J] in
@[simp] theorem actualStockFreeMomentRead_apply (R:Basis (I⊕J) ℝ (N→ℝ)) (v:V) (j:J) :
    actualStockFreeMomentRead R v j=v (actualStockPeriodExponentialJet (R (Sum.inr j))) := rfl

/-- The actual affine shift, including the absolute center and the
possibly nonzero free components of the original complex tail. -/
def actualStockFreeMomentOffset (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (τ:W→V) (z:W) : F :=
  actualStockFreeMomentRead R c+actualStockFreeMomentRead R (τ z)

theorem actualStockFreeMomentOffset_smooth (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (τ:W→V)
    (hτ:ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (actualStockFreeMomentOffset R c τ) :=
  contDiff_const.add ((actualStockFreeMomentRead R).contDiff.comp hτ)

/-- Calibrate the free variable by the original *absolute* free
moment. Reuse the genuine smooth nonlinear shear and its inverse.
It retains the actual complex coordinates and the angular point. -/
def actualStockFreeMomentCalibration (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V)
    (Φ:F≃L[ℝ]F) (τ:W→V) (hτ:ContDiff ℝ ∞ τ) :
    Diffeomorph Iₓ Iₓ X X ∞ :=
  (actualNativeSignedAffineShear Φ (actualStockFreeMomentOffset R c τ)
    (actualStockFreeMomentOffset_smooth R c τ hτ)).symm

theorem actualStockFreeMomentCalibration_apply (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V)
    (Φ:F≃L[ℝ]F) (τ:W→V) (hτ:ContDiff ℝ ∞ τ) (x:X) :
    actualStockFreeMomentCalibration R c Φ τ hτ x=
      (x.1,Φ x.2.1+actualStockFreeMomentOffset R c τ x.2.2,x.2.2) := rfl

theorem actualStockFreeMomentCalibration_inverse (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V)
    (Φ:F≃L[ℝ]F) (τ:W→V) (hτ:ContDiff ℝ ∞ τ) (x:X) :
    (actualStockFreeMomentCalibration R c Φ τ hτ).symm x=
      (x.1,Φ.symm (x.2.1-actualStockFreeMomentOffset R c τ x.2.2),x.2.2) := rfl

variable {E M E' M':Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- The corrected variable of one actual signed stock chart equals
the literal original moment evaluated on all free periods. -/
theorem actualStockFreeMomentCalibration_eq_original
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (x:X) (hx:x∈A.nativeChart.source) :
    let c := μ (A.nativeChart (1,0))
    (actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth x).2.1=
      actualStockFreeMomentRead R (μ (A.nativeChart x)) := by
  intro c
  funext j
  rw [actualStockFreeMomentCalibration_apply,actualStockFreeMomentRead_apply,A.affine x hx]
  change A.coframe x.2.1 j+
      (actualStockFreeMomentRead R c j+actualStockFreeMomentRead R (A.tail x.2.2) j)=
    (c+A.lin x.2.1+A.tail x.2.2) (actualStockPeriodExponentialJet (R (Sum.inr j)))
  rw [actualStockFreeMomentRead_apply,actualStockFreeMomentRead_apply]
  simp only [add_apply,A.linear_free]
  abel

/-- Preserve the physical free coordinate under the actual original
comparison. The two raw free vectors and the two affine tails are
not identified; they may be different. The equality is absolute,
so equality of the two free center values is not assumed. -/
theorem actualStockOverlap_preservesCalibratedFreeMoment
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (ψ':SmoothAction Dɢ G E' M') (μ':M'→V)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞) (hμ:∀q∈b.source,μ' (b q)=μ q)
    (x:X) (hx:x∈(actualNativeMarkedTransition A.nativeChart b A'.nativeChart).source) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    let S := actualStockFreeMomentCalibration R (μ (A.nativeChart (1,0))) A.coframe A.tail A.tail_smooth
    let S' := actualStockFreeMomentCalibration R (μ' (A'.nativeChart (1,0))) A'.coframe A'.tail A'.tail_smooth
    (S' (δ x)).2.1=(S x).2.1 := by
  intro δ S S'
  obtain ⟨h₀,h₁,h₂⟩ := (actualNativeMarkedTransition_source A.nativeChart b A'.nativeChart x).mp hx
  have hy : δ x∈A'.nativeChart.source := A'.nativeChart.map_target h₂
  have he : A'.nativeChart (δ x)=b (A.nativeChart x) := A'.nativeChart.right_inv h₂
  calc
    (S' (δ x)).2.1=actualStockFreeMomentRead R (μ' (A'.nativeChart (δ x))) :=
      actualStockFreeMomentCalibration_eq_original ψ' μ' B R H χ A' (δ x) hy
    _=actualStockFreeMomentRead R (μ (A.nativeChart x)) :=
      congrArg (actualStockFreeMomentRead R) ((congrArg μ' he).trans (hμ _ h₁))
    _=(S x).2.1 := (actualStockFreeMomentCalibration_eq_original ψ μ B R H χ A x h₀).symm

#print axioms actualStockFreeMomentOffset_smooth
#print axioms actualStockFreeMomentCalibration_eq_original
#print axioms actualStockOverlap_preservesCalibratedFreeMoment
end CannasHarness.Chapter28ActualStockFreeMomentCalibration
