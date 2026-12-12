import CannasHarness.Chapter30ActualEquivariantDirectionFlowsOnCommonBand
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawDirectionalFlow
open Ch27NativeCompactFlow
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => Fin 2
local notation "U" => (J→ℝ)
local notation "VD" => CircleProductModel J
local notation "IV" => 𝓘(ℝ,V)
local notation "IU" => 𝓘(ℝ,U)
local notation "IP" => ModelWithCorners.prod IV 𝓘(ℝ,ℝ)
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- A genuine compact proper original rank-two band has physical native
flows with true smooth joint parameter/time dependence in each
coordinate direction and signed-time translations. The same bump is
used for both directions. No flow or common chart is supplied. -/
theorem raw_standard_rank_two_original_signed_direction_flows :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction VD (J→Circle) V M) (μ : M→U),
      ContMDiff IV IU ∞ μ → IsProperMap μ →
      (∀ g p, μ (ψ.action g p)=μ p) →
      ∀ a : U, (∀ p : M, μ p=a → Surjective (mfderiv IV IU μ p)) →
      ∃ c : ContDiffBump a,
       ∀ i : J, ∃ (Vᵢ : SmoothVectorField V M) (P : ActualNativeCompleteFlow Vᵢ),
        ContMDiff IP IV ∞ P.eval ∧
        (∀ g p t, P.eval (ψ.action g p,t)=ψ.action g (P.eval (p,t))) ∧
        (∀ p (T : ℝ), 0<T → dist (μ p) a+T*‖(Pi.single i (1:ℝ) : U)‖≤c.rIn →
          ∀ t∈Ioo (-T) T, μ (P.eval (p,t))=μ p+t • (Pi.single i (1:ℝ) : U)) := by
  letI := standardCircleProductChartedSpace J
  letI : LieGroup 𝓘(ℝ,VD) ∞ (J→Circle) := standardCircleProductLieGroup J
  letI : MeasurableSpace (J→Circle) := borel _
  letI : BorelSpace (J→Circle) := ⟨rfl⟩
  intro ψ μ hμ hProper hInv a hReg
  obtain ⟨c,hc⟩ := actual_original_equivariant_complete_direction_flows ψ μ hμ hProper hInv a hReg
  exact ⟨c,fun i => hc (Pi.single i (1:ℝ) : U)⟩

#print axioms raw_standard_rank_two_original_signed_direction_flows
end CannasHarness.Smooth.Ch30BookCircle.RawDirectionalFlow
