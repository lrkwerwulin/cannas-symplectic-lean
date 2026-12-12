import CannasHarness.Chapter28ActualStockSignedAffineRead
import CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
import CannasHarness.Chapter28ActualOriginalWholeStockSignedChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockSignedAffineRead

section Phase
variable (I:Type) [Fintype I]
local notation "W" => (I→ℂ)

/-- The same actual stock complex rotation, bundled as its full group
representation, without reducing to the tangent Lie algebra. -/
def actualStockComplexRotationHom : (I→Circle)→*(W≃L[ℝ]W) where
  toFun := actualStockComplexRotation
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext x i
    change ((1:Circle):ℂ)*x i=x i
    rw [Circle.coe_one,one_mul]
  map_mul' a b := by
    apply ContinuousLinearEquiv.ext
    funext x i
    change (((a i*b i:Circle)):ℂ)*x i=(a i:ℂ)*((b i:ℂ)*x i)
    rw [Circle.coe_mul,mul_assoc]

variable {G:Type} [Group G] (H:Subgroup G)

def actualFullStockCharacterRepresentation (χ:H→*(I→Circle)) : H→*(W≃L[ℝ]W) :=
  (actualStockComplexRotationHom I).comp χ

omit [Fintype I] in
@[simp] theorem actualFullStockCharacterRepresentation_apply (χ:H→*(I→Circle)) (h:H) (w:W) (i:I) :
    actualFullStockCharacterRepresentation I H χ h w i=(χ h i:ℂ)*w i := rfl
end Phase

variable {N I J E M:Type} [Fintype N] [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "D" => CircleProductModel N
local notation "Dₗ" => CircleProductModel J
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "Y" => (J→ℝ)
local notation "W" => (I→ℂ)
local notation "V" => Y×W
local notation "X" => L×V
local notation "Iₓ" => 𝓘(ℝ,Dₗ×V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => actualStockTransverseRotation Y
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (Dₗ×V) X := prodChartedSpace Dₗ L V V

/-- Turn the actual signed native chart into the literal record consumed
by the previously verified symplectic comparison, with no change to
its domain, chart maps or true full marked stabilizer. The actual affine
linear covector and the quadratic tail are reconstructed from all
evaluations in the same marked native basis. -/
def actualStockAffineEntryOfSigned
    (ψ:SmoothAction D G E M) (μ:M→D→L[ℝ]ℝ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*(I→Circle))
    (hMark:∀t:I→Circle,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (hAxis:∀l:L,(l,(0:V))∈e.source)
    (hAct:∀(l:L)(t:I→Circle)(x:X),x∈e.source→
      (l*x.1,T t x.2)∈e.source ∧ e (l*x.1,T t x.2)=
        ψ.action (actualBookStockFreeMonomial B l*integerTorusHom (fun n i↦B (Sum.inl i) n) t) (e x))
    (hF:∀x∈e.source,∀j:J,
      μ (e x) (actualStockPeriodExponentialJet (R (Sum.inr j)))=
        μ (e (1,0)) (actualStockPeriodExponentialJet (R (Sum.inr j)))+x.2.1 j)
    (hA:∀x∈e.source,∀i:I,
      μ (e x) (actualStockPeriodExponentialJet (R (Sum.inl i)))=
        μ (e (1,0)) (actualStockPeriodExponentialJet (R (Sum.inl i)))-Complex.normSq (x.2.2 i)) :
    ActualStockMixedAffineChart Y B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ := by
  let ρ := actualFullStockCharacterRepresentation I H χ.toMonoidHom
  have hR (h:H) (x:V) : T (χ h) x=(x.1,ρ h x.2) := rfl
  have hχ (h:H) : integerTorusHom (fun n i↦B (Sum.inl i) n) (χ h)=h.val := by
    have h := hMark (χ h)
    rw [χ.symm_apply_apply] at h
    exact h.symm
  refine {
    nativeChart := e
    coframe := ContinuousLinearEquiv.refl ℝ Y
    lin := actualStockSignedAffineLinear R
    tail := actualStockSignedAffineTail R
    tail_smooth := actualStockSignedAffineTail_smooth R
    tail_zero := actualStockSignedAffineTail_zero R
    axis := hAxis
    stable := ?_
    equivariant := ?_
    affine := ?_
    linear_free := ?_
    linear_active := ?_
    tail_active := ?_ }
  · intro l h x hx
    exact (hR h x.2) ▸ (hAct l (χ h) x hx).1
  · intro l h x hx
    have h := (hAct l (χ h) x hx).2
    rw [hR,hχ] at h
    exact h
  · intro x hx
    apply actualStockSignedAffineReadout_of_columns R (μ (e x)) (μ (e (1,0))) x.2.1 x.2.2
    · intro j
      rw [actualBookMarkedNativeBasis_apply]
      exact hF x hx j
    · intro i
      rw [actualBookMarkedNativeBasis_apply]
      exact hA x hx i
  · intro y j
    rw [←actualBookMarkedNativeBasis_apply]
    exact actualStockSignedAffineLinear_free R y j
  · intro y i
    rw [←actualBookMarkedNativeBasis_apply]
    exact actualStockSignedAffineLinear_active R y i
  · intro w i
    change actualStockSignedAffineTail R w (actualStockPeriodExponentialJet (R (Sum.inl i)))=
      -(1*Complex.normSq (w i))
    rw [←actualBookMarkedNativeBasis_apply,one_mul]
    exact actualStockSignedAffineTail_active R w i

#print axioms actualFullStockCharacterRepresentation_apply
#print axioms actualStockAffineEntryOfSigned
end CannasHarness.Chapter28ActualSignedChartAffineEntry
