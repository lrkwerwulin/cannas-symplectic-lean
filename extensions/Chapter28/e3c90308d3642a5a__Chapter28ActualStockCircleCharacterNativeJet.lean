import CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity
import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockCircleCharacterNativeJet
open CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K]
local notation "T" => (K→Circle)
local notation "V" => (K→ℝ)
local notation "D" => (CircleProductModel K)
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance stockChars : ChartedSpace D T := standardCircleProductChartedSpace K

def actualStockCircleCharacterJet (χ : T→*Circle) : D→L[ℝ]ℂ :=
  mfderiv IT IC (fun g : T↦(χ g:ℂ)) (1:T)

/-- Every actual point of the stock product lies on a literal
period-one one-parameter line. Its native derivative, not a
prescribed chart basis, is the stock exponential jet. -/
theorem exists_actualStockPeriodLine_through (z : T) :
    ∃ (γ : ℝ→T) (v : D),
      γ 0=1 ∧ γ 1=z ∧ (∀ t s : ℝ,γ (t+s)=γ t*γ s) ∧
      HasMFDerivAt IR IT γ 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  let a : V := fun k↦Complex.arg (z k : ℂ)/(2*Real.pi)
  let l : ℝ→V := fun t↦t•a
  let e := actualStockPeriodExp (K:=K)
  let γ : ℝ→T := e ∘ l
  let v : D := actualStockPeriodExponentialJet (K:=K) a
  have hl0 : l 0=0 := zero_smul _ _
  have hl : HasMFDerivAt IR IV l 0 (ContinuousLinearMap.toSpanSingleton ℝ a) := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const a).hasFDerivAt).hasMFDerivAt
  have he : HasMFDerivAt IV IT e (l 0) (actualStockPeriodExponentialJet (K:=K)) := by
    rw [hl0]
    exact ((actualStockPeriodExp_native_smooth (K:=K)).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨γ,v,(congrArg e hl0).trans actualStockPeriodExp_zero,?_,?_,?_⟩
  · funext k
    change Circle.exp (2*Real.pi*((1:ℝ)*a k))=z k
    rw [one_mul]
    change Circle.exp (2*Real.pi*(Complex.arg (z k : ℂ)/(2*Real.pi)))=z k
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero),Circle.exp_arg]
  · intro t s
    change e ((t+s)•a)=e (t•a)*e (s•a)
    rw [add_smul]
    exact actualStockPeriodExp_add (t•a) (s•a)
  · have h := he.comp (0:ℝ) hl
    have hh : (actualStockPeriodExponentialJet (K:=K)).comp (ContinuousLinearMap.toSpanSingleton ℝ a)=
        ContinuousLinearMap.toSpanSingleton ℝ v := by
      apply ContinuousLinearMap.ext
      intro t
      change actualStockPeriodExponentialJet (t•a)=t•actualStockPeriodExponentialJet a
      rw [map_smul]
    exact hh ▸ h

/-- Equal native differentials at identity of actual smooth stock
torus characters give identical characters on the *entire* torus.
No character classification, matrix model or assumed linear lift. -/
theorem actualStockCircleCharacter_eq_of_nativeJet
    (χ ψ : T→*Circle)
    (hχ : ContMDiff IT IC ∞ (fun g : T↦(χ g:ℂ)))
    (hψ : ContMDiff IT IC ∞ (fun g : T↦(ψ g:ℂ)))
    (h : actualStockCircleCharacterJet χ=actualStockCircleCharacterJet ψ) :
    χ=ψ := by
  apply MonoidHom.ext
  intro z
  obtain ⟨γ,v,hγ0,hγ1,hγMul,hγD⟩ := exists_actualStockPeriodLine_through z
  let F : ℝ→ℂ := fun t↦(χ (γ t):ℂ)
  let G : ℝ→ℂ := fun t↦(ψ (γ t):ℂ)
  let a : ℂ := actualStockCircleCharacterJet χ v
  have h1 : HasMFDerivAt IT IC (fun g : T↦(χ g:ℂ)) (γ 0) (actualStockCircleCharacterJet χ) := by
    rw [hγ0]
    exact (hχ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt IT IC (fun g : T↦(ψ g:ℂ)) (γ 0) (actualStockCircleCharacterJet χ) := by
    rw [hγ0,h]
    exact (hψ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hf : HasDerivAt F a 0 := by
    have hp := (h1.comp (0:ℝ) hγD).hasFDerivAt.hasDerivAt
    change HasDerivAt F (actualStockCircleCharacterJet χ ((1:ℝ)•v)) 0 at hp
    simpa only [one_smul] using hp
  have hg : HasDerivAt G a 0 := by
    have hp := (h2.comp (0:ℝ) hγD).hasFDerivAt.hasDerivAt
    change HasDerivAt G (actualStockCircleCharacterJet χ ((1:ℝ)•v)) 0 at hp
    simpa only [one_smul] using hp
  have hF (t s : ℝ) : F (t+s)=F t*F s := by simp [F,hγMul]
  have hG (t s : ℝ) : G (t+s)=G t*G s := by simp [G,hγMul]
  have eq := actual_complex_parameter_eq_of_initial_derivative F G hF hG (by simp [F,hγ0])
    (by simp [G,hγ0]) (fun t↦Circle.coe_ne_zero _) a hf hg
  apply Subtype.ext
  have hz := congrFun eq 1
  change (χ (γ 1):ℂ)=(ψ (γ 1):ℂ) at hz
  exact hγ1 ▸ hz

/-- The actual finite character families are identified pointwise
once jets agree on the same true real period basis, with the
specified reindexing of primitive normal directions. -/
theorem actualStockCircleCharacters_reindex_of_basisJets {I J B : Type}
    (e : J≃I) (b : Basis B ℝ D)
    (χ : I→T→*Circle) (ψ : J→T→*Circle)
    (hχ : ∀ i,ContMDiff IT IC ∞ (fun g : T↦(χ i g:ℂ)))
    (hψ : ∀ j,ContMDiff IT IC ∞ (fun g : T↦(ψ j g:ℂ)))
    (h : ∀ j k,actualStockCircleCharacterJet (ψ j) (b k)=actualStockCircleCharacterJet (χ (e j)) (b k)) :
    ∀ j : J,ψ j=χ (e j) := by
  intro j
  apply actualStockCircleCharacter_eq_of_nativeJet _ _ (hψ j) (hχ (e j))
  apply ContinuousLinearMap.ext
  intro v
  have hD : (actualStockCircleCharacterJet (ψ j)).toLinearMap=
      (actualStockCircleCharacterJet (χ (e j))).toLinearMap := b.ext (h j)
  exact LinearMap.congr_fun hD v

end CannasHarness.Chapter28ActualStockCircleCharacterNativeJet
