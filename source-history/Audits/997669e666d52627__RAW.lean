import CannasHarness.Chapter18ActualOriginalPoissonLeibniz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Direct reading of the original smooth functions and of the positive
contraction in an actual canonical two-dimensional phase space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Manifold
open CannasHarness.Ch18OriginalPoissonLeibniz

namespace RawOriginalPoissonLeibniz

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_original_poisson_product
    (W : (p : M) → TangentSpace IE p [⋀^Fin 2]→L[ℝ] ℝ)
    (hW : ∀ (p : M) (u : TangentSpace IE p), (∀ v : TangentSpace IE p, W p ![u,v] = 0) → u = 0)
    (f g h : M → ℝ) (hg : ContMDiff IE IR ∞ g) (hh : ContMDiff IE IR ∞ h) (p : M) :
    let X (H : M → ℝ) := nativeHamiltonVector W hW H p
    (∀ v : TangentSpace IE p, W p ![X (g*h),v] = mfderiv IE IR (g*h) p v) ∧
    (X (g*h) = g p • X h + h p • X g) ∧
    W p ![X f, X (g*h)] =
      (W p ![X f, X g]) * h p + g p * (W p ![X f, X h]) := by
  intro X
  have hgd := hg.mdifferentiableAt (x := p) (by simp)
  have hhd := hh.mdifferentiableAt (x := p) (by simp)
  exact ⟨nativeHamiltonVector_contract W hW (g*h) p,
    nativeHamiltonVector_mul W hW hgd hhd,
    original_poisson_leibniz_at W hW f hgd hhd⟩

abbrev Phase := ℝ × ℝ
local notation "IP" => 𝓘(ℝ,Phase)

private def areaTensor : Phase [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update_of_ne] <;> ring
  map_update_smul' v i c x := by
    fin_cases i <;> simp [Function.update_of_ne] <;> ring
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  cont := by fun_prop

private def areaForm (_ : Phase) : Phase [⋀^Fin 2]→L[ℝ] ℝ := areaTensor

private theorem areaValue (p : Phase) (x y : Phase) :
    twoFormValue (E := Phase) areaForm p x y = x.1*y.2-x.2*y.1 := by
  rfl

private theorem nondegenerateArea : NativeNondegenerate (E := Phase) areaForm := by
  intro p x hx
  let u : Phase := x
  have h₁ := hx (show Phase from (0,1))
  have h₂ := hx (show Phase from (1,0))
  rw [areaValue] at h₁ h₂
  change u = (0,0)
  apply Prod.ext
  · simpa using h₁
  · exact neg_eq_zero.mp (by simpa using h₂)

private def Q (p : Phase) : ℝ := p.1
private def P (p : Phase) : ℝ := p.2

/-- A signed, nonzero calibration with the actual canonical form
dq ∧ dp, and actual quadratic real coordinate multiplication. -/
theorem raw_canonical_q_p_squared :
    nativePoisson (E := Phase) areaForm nondegenerateArea Q P (3,2) = 1 ∧
    nativePoisson (E := Phase) areaForm nondegenerateArea Q (P*P) (3,2) = 4 := by
  let z : Phase := (3,2)
  have hQ : HasFDerivAt Q (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hP : HasFDerivAt P (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hXQ : nativeHamiltonVector (E := Phase) areaForm nondegenerateArea Q z =
      (show Phase from (0,-1)) := by
    apply nativeHamiltonVector_unique _ nondegenerateArea
    intro v
    rw [areaValue,mfderiv_eq_fderiv,hQ.fderiv]
    simp
    rfl
  have hXP : nativeHamiltonVector (E := Phase) areaForm nondegenerateArea P z =
      (show Phase from (1,0)) := by
    apply nativeHamiltonVector_unique _ nondegenerateArea
    intro v
    rw [areaValue,mfderiv_eq_fderiv,hP.fderiv]
    simp
    rfl
  have hpair : nativePoisson (E := Phase) areaForm nondegenerateArea Q P z = 1 := by
    unfold nativePoisson
    rw [hXQ,hXP,areaValue]
    norm_num
  have hPd : MDifferentiableAt IP IR P z := hP.differentiableAt.mdifferentiableAt
  refine ⟨hpair,?_⟩
  have h := original_poisson_leibniz_at (E := Phase) areaForm nondegenerateArea Q hPd hPd
  rw [hpair] at h
  norm_num [P,z] at h
  exact h

#print axioms raw_original_poisson_product
#print axioms raw_canonical_q_p_squared

end RawOriginalPoissonLeibniz
