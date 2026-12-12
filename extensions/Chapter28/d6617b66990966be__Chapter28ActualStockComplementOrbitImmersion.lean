import CannasHarness.Chapter28NativeOrbitCurveJetInjective
import CannasHarness.Chapter28ActualStockPeriodExponentialJet
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockComplementOrbitImmersion
open CannasHarness.Chapter28NativeOrbitCurveJetInjective
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold
variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction (K→Circle) M]
local notation "B₀" => CircleProductModel K
local notation "T" => (K→Circle)
local notation "Iᵀ" => 𝓘(ℝ,B₀)
local notation "Iᴹ" => 𝓘(ℝ,E)

/-- For a genuine smooth action of the literal stock period-one
torus, an injective original orbit map has injective NATIVE
differential. No derivative rank or one-parameter coverage is supplied. -/
theorem actualStockComplementOrbit_native_jet_injective
    (p : M) (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun q : T×M↦q.1•q.2))
    (hInj : Injective (fun g : T↦g•p)) :
    letI := standardCircleProductChartedSpace K
    Injective (mfderiv Iᵀ Iᴹ (fun g : T↦g•p) (1:T) : B₀→L[ℝ]E) := by
  letI := standardCircleProductChartedSpace K
  exact actualNativeOrbitJet_injective_of_oneParameters (B:=B₀) (E:=E) p hAct hInj
    actualStockPeriodExponential_realizes_every_velocity

end CannasHarness.Chapter28ActualStockComplementOrbitImmersion
