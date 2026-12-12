import CannasHarness.Chapter28ActualStockPeriodActionJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "B" => CircleProductModel K
local notation "Iᵛ" => 𝓘(ℝ,V)
local notation "Iᵗ" => 𝓘(ℝ,B)
local notation "Iᶜ" => 𝓘(ℝ,K→ℂ)
local notation "e" => (actualStockPeriodExp (K:=K))
local notation "j" => (fun g : T↦fun k↦(g k : ℂ))

omit [Fintype K] in
theorem actualStockPeriodExp_add (x y : V) : e (x+y)=e x*e y := by
  funext k
  change Circle.exp (2*Real.pi*(x k+y k))=Circle.exp (2*Real.pi*x k)*Circle.exp (2*Real.pi*y k)
  rw [←Circle.exp_add,mul_add]

/-- The literal differential of the stock period-one exponential in
the actual inherited native product atlas, not a chosen Lie basis. -/
def actualStockPeriodExponentialJet : V→L[ℝ]B :=
  letI := standardCircleProductChartedSpace K
  mfderiv Iᵛ Iᵗ e 0

/-- Calibrate the actual native jet by the genuine smooth inclusion
into the original complex product: its signed scale is exactly 2πi. -/
theorem actualStockPeriodExponentialJet_complex (v : V) :
    letI := standardCircleProductChartedSpace K
    (mfderiv Iᵗ Iᶜ j (1:T) : B→L[ℝ](K→ℂ)) (actualStockPeriodExponentialJet v)=
      fun k↦((2*Real.pi*v k : ℝ):ℂ)*Complex.I := by
  letI := standardCircleProductChartedSpace K
  let a : ℝ→V := fun t↦t•v
  have ha : HasMFDerivAt 𝓘(ℝ,ℝ) Iᵛ a 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have he := (actualStockPeriodExp_native_smooth (K:=K)).mdifferentiableAt (x:=a 0) (by simp)
  have hj := (standardCircleProduct_complex_coe_contMDiff K).mdifferentiableAt
    (x:=e (a 0)) (by simp)
  have h := (hj.hasMFDerivAt.comp (a 0) he.hasMFDerivAt).comp (0:ℝ) ha
  have hCal : HasDerivAt ((j ∘ e) ∘ a) (fun k↦((2*Real.pi*v k : ℝ):ℂ)*Complex.I) 0 := by
    apply hasFDerivAtFilter_pi'.mpr
    intro k
    change HasDerivAt (fun t : ℝ↦Complex.exp (((2*Real.pi*(t*v k):ℝ):ℂ)*Complex.I))
      (((2*Real.pi*v k : ℝ):ℂ)*Complex.I) 0
    have hd : HasDerivAt (fun t : ℝ↦2*Real.pi*(t*v k)) (2*Real.pi*v k) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const (v k)).const_mul (2*Real.pi))
    simpa using (hd.ofReal_comp.mul_const Complex.I).cexp
  have hd := h.hasFDerivAt.hasDerivAt.unique hCal
  have ha0 : a 0=0 := zero_smul _ _
  have h1 : e (a 0)=(1:T) := (congrArg e ha0).trans actualStockPeriodExp_zero
  change (mfderiv Iᵗ Iᶜ j (e (a 0)) : B→L[ℝ](K→ℂ))
    ((mfderiv Iᵛ Iᵗ e (a 0) : V→L[ℝ]B) ((1:ℝ)•v))=_ at hd
  rw [h1,ha0,one_smul] at hd
  exact hd

/-- The actual native jet is bijective: projection to the ambient
complex coordinates detects every real direction, and the literal
product atlas has exactly the same real dimension. -/
theorem actualStockPeriodExponentialJet_bijective :
    Bijective (actualStockPeriodExponentialJet (K:=K)) := by
  letI := standardCircleProductChartedSpace K
  have hI : Injective (actualStockPeriodExponentialJet (K:=K)) := by
    intro v w h
    have eq₀ := (actualStockPeriodExponentialJet_complex v).symm.trans
      ((congrArg (mfderiv Iᵗ Iᶜ j (1:T) : B→L[ℝ](K→ℂ)) h).trans
        (actualStockPeriodExponentialJet_complex w))
    funext k
    have h' := mul_right_cancel₀ Complex.I_ne_zero (congrFun eq₀ k)
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero)
      (Complex.ofReal_injective h')
  have hdim : finrank ℝ V=finrank ℝ B := by
    rw [Module.finrank_pi, Module.finrank_pi_fintype]
    simp
  exact ⟨hI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f:=(actualStockPeriodExponentialJet (K:=K)).toLinearMap)).mp hI⟩

/-- Every true native tangent vector of the actual stock torus is
the initial velocity of a genuine smooth period-normalized
one-parameter subgroup. -/
theorem actualStockPeriodExponential_realizes_every_velocity (u : B) :
    letI := standardCircleProductChartedSpace K
    ∃ γ : ℝ→T,ContMDiff 𝓘(ℝ,ℝ) Iᵗ ∞ γ ∧ γ 0=1 ∧
      (∀ t s : ℝ,γ (t+s)=γ t*γ s) ∧
      HasMFDerivAt 𝓘(ℝ,ℝ) Iᵗ γ 0 (ContinuousLinearMap.toSpanSingleton ℝ u) := by
  letI := standardCircleProductChartedSpace K
  obtain ⟨v,hv⟩ := (actualStockPeriodExponentialJet_bijective (K:=K)).2 u
  let a : ℝ→V := fun t↦t•v
  let γ : ℝ→T := e ∘ a
  have ha : ContMDiff 𝓘(ℝ,ℝ) Iᵛ ∞ a := (contDiff_id.smul contDiff_const).contMDiff
  have ha0 : a 0=0 := zero_smul _ _
  have hat : HasMFDerivAt 𝓘(ℝ,ℝ) Iᵛ a 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  refine ⟨γ,actualStockPeriodExp_native_smooth.comp ha,?_,?_,?_⟩
  · exact (congrArg e ha0).trans actualStockPeriodExp_zero
  · intro t s
    change e ((t+s)•v)=e (t•v)*e (s•v)
    rw [add_smul,actualStockPeriodExp_add]
  · have he := (actualStockPeriodExp_native_smooth (K:=K)).mdifferentiableAt (x:=(0:V)) (by simp)
    have hed : HasMFDerivAt Iᵛ Iᵗ e (a 0) (actualStockPeriodExponentialJet (K:=K)) :=
      ha0.symm ▸ he.hasMFDerivAt
    have h := hed.comp (0:ℝ) hat
    have eq₀ : (actualStockPeriodExponentialJet (K:=K)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)=
        ContinuousLinearMap.toSpanSingleton ℝ u := by
      apply ContinuousLinearMap.ext
      intro t
      change actualStockPeriodExponentialJet (t•v)=t•u
      rw [map_smul,hv]
    rwa [eq₀] at h

end CannasHarness.Chapter28ActualStockPeriodExponentialJet
