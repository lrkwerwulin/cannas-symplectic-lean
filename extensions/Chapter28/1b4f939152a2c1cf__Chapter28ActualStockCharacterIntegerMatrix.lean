import CannasHarness.Chapter28ActualPeriodicCharacterIntegralRate
import CannasHarness.Chapter28ActualStockCircleCharacterNativeJet
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockCharacterIntegerMatrix
open CannasHarness.Chapter28ActualPeriodicCharacterIntegralRate
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I K : Type} [Fintype I] [DecidableEq I]
local notation "H" => (I→Circle)
local notation "D" => CircleProductModel I
local notation "V" => (I→ℝ)
local notation "IH" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance stockCharts : ChartedSpace D H := standardCircleProductChartedSpace I

def actualStockSinglePeriodLine (i : I) (t : ℝ) : H :=
  actualStockPeriodExp (Pi.single i t)

omit [Fintype I] in
theorem actualStockSinglePeriodLine_coordinate (i : I) (t : ℝ) :
    actualStockSinglePeriodLine i t=Pi.mulSingle i (Circle.exp (2*Real.pi*t)) := by
  funext j
  by_cases h : j=i
  · subst j
    simp [actualStockSinglePeriodLine,actualStockPeriodExp,
      CannasHarness.Chapter28ActualExponentialPhaseLog.actualPeriodPhase]
  · simp [actualStockSinglePeriodLine,actualStockPeriodExp,
      CannasHarness.Chapter28ActualExponentialPhaseLog.actualPeriodPhase,h]

theorem actualStockSinglePeriodLine_native_smooth (i : I) :
    ContMDiff IR IH ∞ (actualStockSinglePeriodLine i) := by
  let v : V := Pi.single i (1:ℝ)
  have h : (fun t : ℝ↦t•v)=(fun t : ℝ↦Pi.single i t) := by
    funext t j
    simp [v,Pi.single_apply]
  have hS : ContMDiff IR IV ∞ (fun t : ℝ↦t•v) :=
    (contDiff_id.smul contDiff_const).contMDiff
  rw [h] at hS
  exact (actualStockPeriodExp_native_smooth (K:=I)).comp hS

def actualStockCharacterSingleDerivative (χ : H→*Circle) (i : I) : ℂ :=
  deriv (fun t : ℝ↦(χ (actualStockSinglePeriodLine i t):ℂ)) 0

/-- Each actual native character has an exact integral signed
matrix row on the claimed original stock marking. The ALL
group phase and the genuine original derivative are included. -/
theorem actualStockCharacter_has_native_integer_row (χ : H→*Circle)
    (hχ : ContMDiff IH IC ∞ (fun g : H↦(χ g:ℂ))) :
    ∃ a : I→ℤ,
      (∀ i,actualStockCharacterSingleDerivative χ i=(((2*Real.pi*(a i:ℝ):ℝ):ℂ)*Complex.I)) ∧
      ∀ g : H,χ g=∏ i,(g i)^(a i) := by
  have hx (i : I) : ∃ k : ℤ,
      actualStockCharacterSingleDerivative χ i=(((2*Real.pi*(k:ℝ):ℝ):ℂ)*Complex.I) ∧
      ∀t : ℝ,χ (actualStockSinglePeriodLine i t)=Circle.exp (2*Real.pi*(k:ℝ)*t) := by
    let f : ℝ→Circle := fun t↦χ (actualStockSinglePeriodLine i t)
    have hF : ContDiff ℝ ∞ (fun t : ℝ↦(f t:ℂ)) :=
      (hχ.comp (actualStockSinglePeriodLine_native_smooth i)).contDiff
    apply actualPeriodicCircleParameter_integer_rate f
    · change χ (actualStockSinglePeriodLine i 0)=1
      simp [actualStockSinglePeriodLine_coordinate]
    · change χ (actualStockSinglePeriodLine i 1)=1
      rw [actualStockSinglePeriodLine_coordinate,mul_one,Circle.exp_two_pi]
      simp
    · intro t s
      change χ (actualStockPeriodExp (Pi.single i (t+s)))=
        χ (actualStockPeriodExp (Pi.single i t))*χ (actualStockPeriodExp (Pi.single i s))
      have hAdd : (Pi.single i (t+s):V)=Pi.single i t+Pi.single i s := by
        funext j
        by_cases h : j=i <;> simp [h]
      rw [hAdd,actualStockPeriodExp_add,map_mul]
    · exact (hF.differentiable (by simp) 0).hasDerivAt
  choose a hA hCurve using hx
  refine ⟨a,hA,?_⟩
  have hp (i : I) (z : Circle) : χ (Pi.mulSingle i z)=z^(a i) := by
    let t := Complex.arg (z:ℂ)/(2*Real.pi)
    have hz : Circle.exp (2*Real.pi*t)=z := by
      change Circle.exp (2*Real.pi*(Complex.arg (z:ℂ)/(2*Real.pi)))=z
      rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero),Circle.exp_arg]
    have he : 2*Real.pi*(a i:ℝ)*t=(a i)•(2*Real.pi*t) := by
      rw [zsmul_eq_mul]
      ring
    have hh := hCurve i t
    rw [actualStockSinglePeriodLine_coordinate,hz,he,Circle.exp_zsmul,hz] at hh
    exact hh
  intro g
  calc
    χ g=χ (∏ i,Pi.mulSingle i (g i)) :=
      congrArg χ (Finset.univ_prod_mulSingle g).symm
    _=∏ i,(g i)^(a i) := by rw [map_prod];exact Finset.prod_congr rfl (fun i _↦hp i (g i))

/-- The actual finite smooth family determines one integer matrix,
not just uncoordinated phase witnesses. -/
theorem actualStockCharacters_have_native_integer_matrix (χ : K→H→*Circle)
    (hχ : ∀ k : K,ContMDiff IH IC ∞ (fun g : H↦(χ k g:ℂ))) :
    ∃ M : Matrix K I ℤ,
      (∀ k i,actualStockCharacterSingleDerivative (χ k) i=
        (((2*Real.pi*(M k i:ℝ):ℝ):ℂ)*Complex.I)) ∧
      ∀ k (g : H),χ k g=∏ i,(g i)^(M k i) := by
  choose A hD hG using fun k : K↦actualStockCharacter_has_native_integer_row (χ k) (hχ k)
  exact ⟨A,hD,hG⟩

end CannasHarness.Chapter28ActualStockCharacterIntegerMatrix
