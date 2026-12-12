import CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
import CannasHarness.Chapter27NativeCriticalFixedCircle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Filter Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter29StandardCircleProductManifold

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "G" => (N→Circle)
local notation "DG" => CircleProductModel N
local notation "C" => (Fin 1→Circle)
local notation "DC" => CircleProductModel (Fin 1)
local instance stockAtlas : ChartedSpace DG G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup 𝓘(ℝ,DG) ∞ G := standardCircleProductLieGroup N
local instance clockAtlas : ChartedSpace DC C := standardCircleProductChartedSpace (Fin 1)
local instance clockLie : LieGroup 𝓘(ℝ,DC) ∞ C := standardCircleProductLieGroup (Fin 1)

variable (ψ : SmoothAction (CircleProductModel N) (N→Circle) E M)
  (Ω : SymplecticForm E M) (μ : M→(CircleProductModel N)→L[ℝ]ℝ)
variable (hμ : IsMomentMap (D:=CircleProductModel N) («G»:=N→Circle) (E:=E) (M:=M) ψ Ω μ) (p:M)

/-- The original moment in period-one dual coordinates of the same
stock torus, using the actual derivative (not a new angle convention). -/
def actualStockMarkedMomentCovector (q:M) : (N→ℝ)→L[ℝ]ℝ :=
  (μ q).comp (actualStockPeriodExponentialJet (K:=N))

omit [TopologicalSpace M] in
/-- Actual restricted Hamiltonian component along the genuine stock
period-one clock, as the native signed column of the original moment. -/
theorem actualStockIntegerRestrictedMoment_eval (v:N→ℤ) (q:M) :
    restrictedMoment (D':=DC) μ (actualStockIntegerCircle v) q actualStockCirclePeriodGenerator=
      actualStockMarkedMomentCovector μ q (realIntegerLatticePoint v) := by
  change μ q (restrictionDerivative («D»:=DG) (D':=DC) (actualStockIntegerCircle v)
    actualStockCirclePeriodGenerator)=_
  exact congrArg (fun v : DG↦μ q v) (actualStockIntegerCircle_native_generator v)

include hμ in
/-- Native Fermat and the genuine rank-one fixed-point theorem,
applied to the actual restricted stock circle, turn a local maximum
of the correctly marked original component into literal full-line
membership in the actual original stabilizer. -/
theorem actualStockIntegralLine_mem_stabilizer_of_localMax (v:N→ℤ)
    (hmax : IsLocalMax (fun q:M↦
      actualStockMarkedMomentCovector μ q (realIntegerLatticePoint v)) p) :
    ∀ t:ℝ,actualTorusPeriodization (t•realIntegerLatticePoint v)∈ψ.stabilizer p := by
  let σ := actualStockIntegerCircle v
  let a := restrictedAction ψ σ (actualStockIntegerCircle_smooth v)
  let m := restrictedMoment (D':=DC) μ σ
  let X := actualStockCirclePeriodGenerator
  have hm : IsMomentMap a Ω m :=
    restricted_isMomentMap ψ σ (actualStockIntegerCircle_smooth v) Ω μ hμ
  have heq : (fun q:M↦m q X)=
      (fun q:M↦actualStockMarkedMomentCovector μ q (realIntegerLatticePoint v)) :=
    funext (actualStockIntegerRestrictedMoment_eval μ v)
  have hmx : IsLocalMax (fun q:M↦m q X) p := heq.symm ▸ hmax
  have hd := native_local_max_derivative_zero (fun q:M↦m q X)
    (hm.smooth.clm_apply contMDiff_const) p hmx
  have hdim : Module.finrank ℝ DC=1 := by simp [CircleProductModel,Module.finrank_pi_fintype]
  have hFix := (one_dimensional_critical_iff_fixed a Ω m hm hdim X
      actualStockCirclePeriodGenerator_ne_zero p).mp hd
  intro t
  let γ : C := actualTorusPeriodization (t•(1:Fin 1→ℝ))
  have he : σ γ=actualTorusPeriodization (t•realIntegerLatticePoint v) :=
    funext (fun i↦actualStockIntegerCircle_period v t i)
  change ψ.action (actualTorusPeriodization (t•realIntegerLatticePoint v)) p=p
  rw [←he]
  exact hFix γ

include hμ in
/-- Literal global support of the original marked moment is enough;
no derivative, local chart, or abstract stabilizer inclusion is input. -/
theorem actualStockIntegralLine_mem_stabilizer_of_globalMax (v:N→ℤ)
    (hmax : ∀q:M,actualStockMarkedMomentCovector μ q (realIntegerLatticePoint v)≤
      actualStockMarkedMomentCovector μ p (realIntegerLatticePoint v)) :
    ∀ t:ℝ,actualTorusPeriodization (t•realIntegerLatticePoint v)∈ψ.stabilizer p :=
  actualStockIntegralLine_mem_stabilizer_of_localMax ψ Ω μ hμ p v (Eventually.of_forall hmax)

end CannasHarness.Chapter28ActualStockActiveLineFromNativeMax

