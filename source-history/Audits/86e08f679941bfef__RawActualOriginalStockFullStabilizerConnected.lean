import CannasHarness.Chapter28ActualOriginalStockFullStabilizerConnected
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace RawActualOriginalStockFullStabilizerConnected
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalStockFullStabilizerConnected
local instance rawStockAtlas :
    ChartedSpace (CircleProductModel (Fin 1)) (Fin 1→Circle) := standardCircleProductChartedSpace (Fin 1)
local instance rawStockLie :
    LieGroup 𝓘(ℝ,CircleProductModel (Fin 1)) ∞ (Fin 1→Circle) := standardCircleProductLieGroup (Fin 1)
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M]
theorem raw_true_stock_circle_full_stabilizer_connected
    (φ : SmoothAction (CircleProductModel (Fin 1)) (Fin 1→Circle) E M)
    (Ω : SymplecticForm E M) (μ : M→(CircleProductModel (Fin 1))→L[ℝ]ℝ)
    (hμ : IsMomentMap φ Ω μ) (hs : φ.IsSymplectic Ω)
    (hDim : finrank ℝ E=2)
    (he : ∀ g:Fin 1→Circle,(∀p:M,φ.action g p=p)→g=1) (p:M) :
    IsConnected (φ.stabilizer p : Set (Fin 1→Circle)) :=
  actualOriginalStockFullStabilizer_connected φ Ω p μ hμ hs (by simpa using hDim) he
end RawActualOriginalStockFullStabilizerConnected
#print axioms CannasHarness.Chapter28ActualOriginalStockFullStabilizerConnected.actualFullNativeSliceRep_along_stockPhase_smooth
#print axioms CannasHarness.Chapter28ActualOriginalStockFullStabilizerConnected.exists_actualOriginalStockFullPhaseFrame
#print axioms CannasHarness.Chapter28ActualOriginalStockFullStabilizerConnected.actualOriginalStockFullStabilizer_connected
#print axioms RawActualOriginalStockFullStabilizerConnected.raw_true_stock_circle_full_stabilizer_connected
