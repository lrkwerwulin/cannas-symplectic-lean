import CannasHarness.Chapter24ActualNormalResidualHamiltonian

set_option autoImplicit false
set_option warningAsError true
open Manifold Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch24NativeNormalResidualDual
open CannasHarness.Smooth.Ch24ActualNormalResidualHamiltonian

namespace CannasRaw24ResidualHamilton

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

local notation "P" => firstLevelType N e ψ w μ hm
local notation "Q" => firstQuotientType N e ψ w μ hm

variable {A B : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace A (firstLevelType N e ψ w μ hm)]
  [ChartedSpace B (firstQuotientType N e ψ w μ hm)]
  [IsManifold 𝓘(ℝ,B) ∞ (firstQuotientType N e ψ w μ hm)]
  (r : GivenActualFirstSmoothReduction N e ψ w μ hm A B)

theorem literalFirstQuotientGenerator (X : D) (p : P) :
    let q := firstProjection N e ψ w μ hm
    let α := actualOnLevelAction N e ψ w μ hm r
    let β := actualOnFirstQuotientAction N e ψ w μ hm r
    mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) q p (α.fundamental X p) =
      β.fundamental ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F) (QuotientGroup.mk : G → G ⧸ N) (1 : G)) X) (q p) :=
  genuineFirstProjectionGenerator N e ψ w μ hm r X p

theorem literalDescendedHamiltonDifferential (Y : F) (y : Q) (v : B) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,ℝ)
      (fun t ↦ descendedResidualFunctional N e ψ w μ hm t Y) y v =
      r.reducedForm.form.eval₂ y ((actualOnFirstQuotientAction N e ψ w μ hm r).fundamental Y y) v :=
  residualHamiltonDifferential N e ψ w μ hm r Y y v

theorem nativeResidualMomentMapOnTheSameFirstQuotient :
    IsMomentMap (actualOnFirstQuotientAction N e ψ w μ hm r) r.reducedForm
      (descendedResidualFunctional N e ψ w μ hm) :=
  actualResidualFunctional_isMomentMap N e ψ w μ hm r

#print axioms literalFirstQuotientGenerator
#print axioms literalDescendedHamiltonDifferential
#print axioms nativeResidualMomentMapOnTheSameFirstQuotient
end CannasRaw24ResidualHamilton

