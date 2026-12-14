import CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveToricPhase
import CannasHarness.Chapter28ActualOriginalStockAmbientBochner
import CannasHarness.Chapter28ActualStockStabilizerNativeKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualOriginalStockAmbientBochner

variable {K N E M : Type} [Fintype K] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N → Circle)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "I₉" => 𝓘(ℝ,D)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- The normalized coordinate circle traverses the actual original
ambient period line of its literal column. No missing ambient
complement or initial stock marking appears here. -/
theorem actualUnmarkedPrimitiveMonomial_period_line
    (a : K → N → ℤ) (k : K) (t : ℝ) :
    actualIntegerArrayMonomial a (actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t) =
      actualOriginalStockCircleLine (realIntegerLatticePoint (a k)) t := by
  classical
  simp only [actualOriginalStockCircleLine_periodization,actualIntegerArrayMonomial_periodization,map_smul]
  have he : actualIntegerArrayRealMap a (Pi.basisFun ℝ K k) = realIntegerLatticePoint (a k) := by
    rw [actualIntegerArrayRealMap,Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul]
  rw [he]

omit [Fintype N] in
theorem actualUnmarkedPrimitiveCoordinate_period_same (k : K) (t : ℝ) :
    actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t k = Circle.exp (2*Real.pi*t) := by
  classical
  rw [actualOriginalStockCircleLine_periodization]
  change Circle.exp (2*Real.pi*((t • Pi.basisFun ℝ K k) k)) = _
  simp only [Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_same,smul_eq_mul,mul_one]

omit [Fintype N] in
theorem actualUnmarkedPrimitiveCoordinate_period_other {j k : K} (h : j ≠ k) (t : ℝ) :
    actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t j = 1 := by
  classical
  rw [actualOriginalStockCircleLine_periodization]
  change Circle.exp (2*Real.pi*((t • Pi.basisFun ℝ K k) j)) = 1
  simp [Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_of_ne h]

/-- Exact ambient infinitesimal direction, including the calibrated
period-one stock atlas, of the original kth column. -/
def actualUnmarkedPrimitiveAmbientVelocity (a : K → N → ℤ) (k : K) : D :=
  actualStockPeriodExponentialJet (realIntegerLatticePoint (a k))

omit [Fintype K] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The real ambient period line differentiates to the actual
original vector field before any linearized chart is chosen. -/
theorem actualUnmarkedAmbientCircleAction_hasJet
    (ψ : SmoothAction D G E M) (q : M) (v : N → ℝ) :
    HasMFDerivAt Iᵣ Iₘ (fun t : ℝ ↦ ψ.action (actualOriginalStockCircleLine v t) q) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ.fundamental (actualStockPeriodExponentialJet v) q)) := by
  let g := actualOriginalStockCircleLine v
  let o := fun h : G ↦ ψ.action h q
  have ho : ContMDiff I₉ Iₘ ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h0 : g 0 = 1 := actualOriginalStockCircleLine_zero _
  have ho1 : HasMFDerivAt I₉ Iₘ o (g 0) (mfderiv I₉ Iₘ o 1) := by
    rw [h0]
    exact (ho.mdifferentiableAt (by simp)).hasMFDerivAt
  have hh := ho1.comp (0 : ℝ) (actualOriginalStockCircleLine_hasJet v)
  let L : D →L[ℝ] E := mfderiv I₉ Iₘ o 1
  let u : D := actualStockPeriodExponentialJet v
  have hEq : L.comp (ContinuousLinearMap.toSpanSingleton ℝ u) =
      ContinuousLinearMap.toSpanSingleton ℝ (L u) := by
    apply ContinuousLinearMap.ext
    intro t
    exact L.map_smul t u
  exact hh.congr_mfderiv hEq

variable [FiniteDimensional ℝ E]

/-- Restrict the true original action through the given actual
monomial. Its entire p-fixed group gives a single actual invariant
Bochner chart with both native identity jets. The monomial is not
chosen from an ambient basis and does not alter the original M. -/
theorem exists_actualUnmarkedMonomialBochnerChart
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p) :
    ∃ e : PartialDiffeomorph Iₘ Iₘ M E ∞, p ∈ e.source ∧ e p = 0 ∧ e.symm 0 = p ∧
      HasMFDerivAt Iₘ Iₘ e p (ContinuousLinearMap.id ℝ E) ∧
      (mfderiv Iₘ Iₘ e.symm 0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E ∧
      ∀ q ∈ e.source, ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) q ∈ e.source ∧
        e (ψ.action (actualIntegerArrayMonomial a t) q) =
          (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E) (e q) := by
  let θ := actualUnmarkedOriginalPhaseAction ψ a
  let hpθ : ∀ t : T, θ.action t p = p := hp
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e,hpE,he0,hJet,hEquiv⟩ := exists_actualOriginalStockAmbientBochnerChart θ p hpθ
  have hInv : e.symm 0 = p := he0 ▸ e.left_inv hpE
  have hMd : e.toOpenPartialHomeomorph.MDifferentiable Iₘ Iₘ :=
    ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),e.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  let Dmap : E → (E →L[ℝ] E) := fun y ↦ mfderiv Iₘ Iₘ e.symm y
  let Dp := Dmap (e p)
  let D₀ := Dmap 0
  let B : E →L[ℝ] E := mfderiv Iₘ Iₘ e p
  have hDB : Dp.comp B = ContinuousLinearMap.id ℝ E := hMd.symm_comp_deriv hpE
  have hD : Dp = D₀ := congrArg Dmap he0
  have hB : B = ContinuousLinearMap.id ℝ E := hJet.mfderiv
  have hJ : D₀ = ContinuousLinearMap.id ℝ E := by
    rw [hD,hB,ContinuousLinearMap.comp_id] at hDB
    exact hDB
  exact ⟨e,hpE,he0,hInv,hJet,hJ,hEquiv⟩

#print axioms actualUnmarkedPrimitiveMonomial_period_line
#print axioms actualUnmarkedPrimitiveCoordinate_period_same
#print axioms actualUnmarkedPrimitiveCoordinate_period_other
#print axioms actualUnmarkedAmbientCircleAction_hasJet
#print axioms exists_actualUnmarkedMonomialBochnerChart
end CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
