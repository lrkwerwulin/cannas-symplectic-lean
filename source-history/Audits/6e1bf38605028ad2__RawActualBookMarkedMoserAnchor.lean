import CannasHarness.Chapter28ActualNativeComparisonWholeCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualBookMarkedMoserAnchor
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualBookMarkedMoserAnchor
open CannasHarness.Chapter28ActualNativeComparisonWholeCenter

abbrev T := Fin 2→Circle
abbrev D := CircleProductModel (Fin 2)
local instance stockCharts : ChartedSpace D T := standardCircleProductChartedSpace (Fin 2)

def literalAngularInversion : T→*T :=
  integerTorusHom (fun i j : Fin 2↦if i=j then -1 else 0)

theorem raw_actual_signed_monomial_partial_action
    {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ:SmoothAction D T E M) (η:SymplecticForm E M) (μ:M→D→L[ℝ]ℝ) (hm:IsMomentMap ψ η μ) :
    ∃ ψ' : SmoothAction D T E M,
      (∀ a:T,∀ x:M,ψ'.action a x=ψ.action a⁻¹ x) ∧
      IsMomentMap ψ' η (fun x↦(μ x).comp
        (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) literalAngularInversion (1:T))) := by
  let A := literalAngularInversion
  have ha : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ A :=
    integerTorusHom_smooth (fun i j : Fin 2↦if i=j then -1 else 0)
  have hI (a:T) : A a=a⁻¹ := by
    funext i
    change (∏j:Fin 2,(a j)^(if i=j then (-1:ℤ) else 0))=(a i)⁻¹
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  refine ⟨actualMomentRestrictedAction A ha ψ,?_,actualMomentRestrictionAlongTorus A ha ψ η μ hm⟩
  intro a x
  exact congrArg (fun t:T↦ψ.action t x) (hI a)

abbrev P := ℝ×ℝ
local notation "Iₚ" => 𝓘(ℝ,P)
def swapPlane : PartialDiffeomorph Iₚ Iₚ P P ∞ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph.toPartialDiffeomorph
def identityPlane : PartialDiffeomorph Iₚ Iₚ P P ∞ :=
  (Diffeomorph.refl Iₚ P ∞).toPartialDiffeomorph

theorem raw_actual_nontrivial_native_chart_comparison :
    let x : P := (1,2)
    let C := actualNativeComparedCharts swapPlane identityPlane
    (2,1)∈C.source ∧ C (2,1)=x := by
  exact actualNativeComparedCharts_on_common swapPlane identityPlane (1,2) (mem_univ _) (mem_univ _)

#print axioms actualMomentRestrictedAction
#print axioms actualSmoothAction_element_contMDiff
#print axioms actualSmoothAction_preservesEval₂
#print axioms actualMomentRestrictedAction_fundamental
#print axioms actualAbelianAdjointAtOne_apply
#print axioms actualMomentRestrictionAlongTorus
#print axioms actualNativeChartTensorBilinear_eval
#print axioms exists_actualBookMarkedMoserAnchor
#print axioms actualNativeComparedCharts_source
#print axioms actualNativeComparedCharts_on_common
#print axioms actualNativeComparedCharts_equivariant
#print axioms actualNativeComparedCharts_common_moment
#print axioms actualNativeComparedCharts_pullback_eq_at
#print axioms raw_actual_signed_monomial_partial_action
#print axioms raw_actual_nontrivial_native_chart_comparison
end RawActualBookMarkedMoserAnchor
