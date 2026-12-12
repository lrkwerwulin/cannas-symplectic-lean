import CannasHarness.Chapter28ActualNativeBookActiveFactors

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff
namespace RawActualNativeBookActiveFactors
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local instance actualAtlas : ChartedSpace (CircleProductModel (Fin 2)) (Fin 2→Circle) :=
  standardCircleProductChartedSpace (Fin 2)
local instance actualLie : LieGroup 𝓘(ℝ,CircleProductModel (Fin 2)) ∞ (Fin 2→Circle) :=
  standardCircleProductLieGroup (Fin 2)
variable (ψ : SmoothAction (CircleProductModel (Fin 2)) (Fin 2→Circle) E M)
  (Ω : SymplecticForm E M) (μ : M→(CircleProductModel (Fin 2))→L[ℝ]ℝ)
  (hμ : IsMomentMap ψ Ω μ) (p:M)
private def v : Fin 2→ℤ := ![-2,3]

include hμ in
/-- Genuine original Hamiltonian action and a literal two-coordinate
negative signed direction, no premise on stabilizers or orbit charts. -/
theorem raw_two_coordinate_signed_normal_fixes
    (hmax : ∀ q:M,actualStockMarkedMomentCovector μ q (realIntegerLatticePoint v)≤
      actualStockMarkedMomentCovector μ p (realIntegerLatticePoint v)) :
    ∀ t:ℝ,ψ.action (fun i↦Circle.exp (2*Real.pi*(t*(v i:ℝ)))) p=p := by
  intro t
  exact actualStockIntegralLine_mem_stabilizer_of_globalMax ψ Ω μ hμ p v hmax t

include hμ in
/-- From a local rather than global maximum on the same arbitrary
original manifold, the WHOLE genuine scalar homomorphism acts
trivially at p. The period-one scalar chart covers every phase. -/
theorem raw_actual_scalar_group_fixed_of_local_max
    (hmax : IsLocalMax (fun q:M↦actualStockMarkedMomentCovector μ q (realIntegerLatticePoint v)) p) :
    ∀ g:Fin 1→Circle,ψ.action (actualStockIntegerCircle v g) p=p := by
  intro g
  obtain ⟨t,ht⟩ := periodOneCircle_surjective_open.1 (g 0)
  have hG : actualTorusPeriodization (t•(1:Fin 1→ℝ))=g := by
    funext i
    fin_cases i
    change periodOneCircle (t*1)=g 0
    simpa only [mul_one] using ht
  have hA : actualStockIntegerCircle v (actualTorusPeriodization (t•(1:Fin 1→ℝ)))=
      actualTorusPeriodization (t•realIntegerLatticePoint v) :=
    funext (fun i↦actualStockIntegerCircle_period v t i)
  rw [←hG,hA]
  exact actualStockIntegralLine_mem_stabilizer_of_localMax ψ Ω μ hμ p v hmax t

end RawActualNativeBookActiveFactors

#print axioms CannasHarness.Chapter28ActualStockActiveLineFromNativeMax.actualStockIntegerRestrictedMoment_eval
#print axioms CannasHarness.Chapter28ActualStockActiveLineFromNativeMax.actualStockIntegralLine_mem_stabilizer_of_localMax
#print axioms CannasHarness.Chapter28ActualStockActiveLineFromNativeMax.actualStockIntegralLine_mem_stabilizer_of_globalMax
#print axioms CannasHarness.Chapter28ActualNativeBookActiveFactors.actualNativeHamiltonian_bookActiveMark
#print axioms CannasHarness.Chapter28ActualNativeBookActiveFactors.actualNativeHamiltonian_bookActiveSlice
#print axioms RawActualNativeBookActiveFactors.raw_two_coordinate_signed_normal_fixes
#print axioms RawActualNativeBookActiveFactors.raw_actual_scalar_group_fixed_of_local_max

