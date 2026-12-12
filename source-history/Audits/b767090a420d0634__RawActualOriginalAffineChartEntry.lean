import CannasHarness.Chapter28ActualOriginalAffineChartFromRawTube

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalAffineChartEntry
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockSignedAffineRead
open CannasHarness.Chapter28ActualSignedChartAffineEntry

local notation "I" => Fin 1
local notation "N" => Fin 2
local notation "D" => CircleProductModel N
local notation "Y" => I→ℝ
local notation "W" => I→ℂ
local notation "L" => I→Circle
local notation "G" => N→Circle
local notation "Dₗ" => CircleProductModel I
local notation "X" => L×(Y×W)
local notation "Iₓ" => 𝓘(ℝ,Dₗ×(Y×W))
local instance rawStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance rawFreeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace I
local instance rawMixedAtlas : ChartedSpace (Dₗ×(Y×W)) X := prodChartedSpace Dₗ L (Y×W) (Y×W)

/-- Evaluate the genuinely reconstructed ambient covector on a mixed
tangent, not merely a coordinate direction. The negative quadratic
slot has a negative input coefficient, and the signed result is 14. -/
theorem rawActualSignedMixedCovector (R:Basis (I⊕I) ℝ (N→ℝ)) :
    let u := (2:ℝ)•actualBookMarkedNativeBasis R (Sum.inr 0)-
      (3:ℝ)•actualBookMarkedNativeBasis R (Sum.inl 0)
    (actualStockSignedAffineLinear R (fun _↦4)+actualStockSignedAffineTail R (fun _↦1+Complex.I)) u=14 := by
  let b := actualBookMarkedNativeBasis R
  let Lf : D→L[ℝ]ℝ := actualStockSignedAffineLinear R (fun _↦4)
  let La : D→L[ℝ]ℝ := actualStockSignedAffineTail R (fun _↦1+Complex.I)
  change (Lf+La) ((2:ℝ)•b (Sum.inr 0)-(3:ℝ)•b (Sum.inl 0))=14
  rw [map_sub,map_smul,map_smul]
  simp only [_root_.add_apply,smul_eq_mul,Lf,La,b,actualStockSignedAffineLinear_free,
    actualStockSignedAffineLinear_active,actualStockSignedAffineTail_free,actualStockSignedAffineTail_active]
  norm_num [Complex.normSq_apply]

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Literal rank-two native input record with one true full stabilizer
character. The exact partial map is preserved, not a manufactured one. -/
theorem rawActualSignedChartIsNativeRecord
    (ψ:SmoothAction D G E M) (μ:M→D→L[ℝ]ℝ)
    (B:Basis (I⊕I) ℤ (N→ℤ)) (R:Basis (I⊕I) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*L) (e:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (hMark:∀t:L,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (hAxis:∀l:L,(l,(0:Y×W))∈e.source)
    (hAct:∀(l t:L)(x:X),x∈e.source→
       (l*x.1,actualStockTransverseRotation Y t x.2)∈e.source ∧
       e (l*x.1,actualStockTransverseRotation Y t x.2)=ψ.action
         (actualBookStockFreeMonomial B l*integerTorusHom (fun n i↦B (Sum.inl i) n) t) (e x))
    (hF:∀x∈e.source,∀j:I,
      μ (e x) (actualStockPeriodExponentialJet (R (Sum.inr j)))=
        μ (e (1,0)) (actualStockPeriodExponentialJet (R (Sum.inr j)))+x.2.1 j)
    (hA:∀x∈e.source,∀i:I,
      μ (e x) (actualStockPeriodExponentialJet (R (Sum.inl i)))=
        μ (e (1,0)) (actualStockPeriodExponentialJet (R (Sum.inl i)))-Complex.normSq (x.2.2 i)) :
    ∃ C:ActualStockMixedAffineChart Y B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ,
      C.nativeChart=e ∧
      ∀h:H,∀w:W,actualFullStockCharacterRepresentation I H χ.toMonoidHom h w 0=(χ h 0:ℂ)*w 0 :=
  ⟨actualStockAffineEntryOfSigned ψ μ B R H χ hMark e hAxis hAct hF hA,rfl,fun _ _↦rfl⟩

#print axioms rawActualSignedMixedCovector
#print axioms rawActualSignedChartIsNativeRecord
end CannasHarness.RawActualOriginalAffineChartEntry
