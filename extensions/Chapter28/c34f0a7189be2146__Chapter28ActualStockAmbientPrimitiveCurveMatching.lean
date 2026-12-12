import CannasHarness.Chapter28ActualStockCircleCharacterNativeJet
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity

variable {K : Type} [Fintype K]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,K→ℂ)
local notation "IA" => 𝓘(ℝ,K→ℝ)
local instance nativeTorusChart : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Same exact ambient native jet implies equality of actual
whole one-parameter curves in the stock torus. Apply the
actual first-order equation in each true complex coordinate. -/
theorem actualStockOneParameter_eq_of_ambient_nativeJet
    (γ δ : ℝ→T) (hγ : γ 0=1) (hδ : δ 0=1)
    (hγMul : ∀ t s,γ (t+s)=γ t*γ s) (hδMul : ∀ t s,δ (t+s)=δ t*δ s)
    (V : ℝ→L[ℝ]D) (hγD : HasMFDerivAt IR IT γ 0 V) (hδD : HasMFDerivAt IR IT δ 0 V) :
    γ=δ := by
  let ι : T→K→ℂ := fun g k↦(g k:ℂ)
  have hι : ContMDiff IT IC ∞ ι := standardCircleProduct_complex_coe_contMDiff K
  let A : D→L[ℝ](K→ℂ) := mfderiv IT IC ι (1:T)
  have hA : HasMFDerivAt IT IC ι (1:T) A := (hι.mdifferentiableAt (by simp)).hasMFDerivAt
  funext t k
  let P : (K→ℂ)→L[ℝ]ℂ := ContinuousLinearMap.proj k
  let F : ℝ→ℂ := fun s↦(γ s k:ℂ)
  let G : ℝ→ℂ := fun s↦(δ s k:ℂ)
  have pγ : HasMFDerivAt IT IC ι (γ 0) A := hγ.symm ▸ hA
  have pδ : HasMFDerivAt IT IC ι (δ 0) A := hδ.symm ▸ hA
  have hf : HasDerivAt F (P (A (V 1))) 0 := by
    have hP := (P.hasFDerivAt (x:=ι (γ 0))).hasMFDerivAt
    exact ((hP.comp (γ 0) pγ).comp (0:ℝ) hγD).hasFDerivAt.hasDerivAt
  have hg : HasDerivAt G (P (A (V 1))) 0 := by
    have hP := (P.hasFDerivAt (x:=ι (δ 0))).hasMFDerivAt
    exact ((hP.comp (δ 0) pδ).comp (0:ℝ) hδD).hasFDerivAt.hasDerivAt
  have hF (t s : ℝ) : F (t+s)=F t*F s := by
    simp [F,hγMul]
  have hG (t s : ℝ) : G (t+s)=G t*G s := by
    simp [G,hδMul]
  have hEq := actual_complex_parameter_eq_of_initial_derivative F G hF hG (by simp [F,hγ])
    (by simp [G,hδ]) (fun _↦Circle.coe_ne_zero _) _ hf hg
  exact Subtype.ext (congrFun hEq t)

/-- An actual ambient primitive curve with the same jet as the
marked stock period vector is literally that stock line, on all
real times, not just a match of a tangent line or of its period. -/
theorem actualStockAmbientPrimitiveCurve_eq_stockPeriodLine
    (v : K→ℝ) (γ : ℝ→T) (hγ : γ 0=1)
    (hMul : ∀ t s,γ (t+s)=γ t*γ s)
    (hV : HasMFDerivAt IR IT γ 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet (K:=K) v))) :
    γ = fun t : ℝ↦actualStockPeriodExp (K:=K) (t•v) := by
  let e := actualStockPeriodExp (K:=K)
  let l : ℝ→K→ℝ := fun t↦t•v
  let δ : ℝ→T := e ∘ l
  have hl0 : l 0=0 := zero_smul _ _
  have hδ : δ 0=1 := (congrArg e hl0).trans actualStockPeriodExp_zero
  have hδMul (t s : ℝ) : δ (t+s)=δ t*δ s := by
    change e ((t+s)•v)=e (t•v)*e (s•v)
    rw [add_smul]
    exact actualStockPeriodExp_add _ _
  have hl : HasMFDerivAt IR IA l 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have he : HasMFDerivAt IA IT e (l 0) (actualStockPeriodExponentialJet (K:=K)) := by
    rw [hl0]
    exact ((actualStockPeriodExp_native_smooth (K:=K)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hComp : (actualStockPeriodExponentialJet (K:=K)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)=
      ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet (K:=K) v) := by
    apply ContinuousLinearMap.ext
    intro t
    change actualStockPeriodExponentialJet (t•v)=t•actualStockPeriodExponentialJet v
    rw [map_smul]
  exact actualStockOneParameter_eq_of_ambient_nativeJet γ δ hγ hδ hMul hδMul _ hV
    (hComp ▸ he.comp (0:ℝ) hl)

end CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching
