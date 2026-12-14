import CannasHarness.Chapter23ActualCircleFourCoordinateReduction

/-! Independent literal instantiation of the four-coordinate proof.
The coordinates are ordered (θ, μ, η₁, η₂). The inputs are the
displayed Hamilton equation and the actual ambient two-tensor. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CannasHarness.Ch23CircleFourCoordinateReduction

namespace CannasHarness.Ch23CircleFourCoordinateReductionRaw

theorem literal_circle_four_lowbrow_reduction
    (ω : (Fin 4 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ v : Fin 4 → ℝ, ω ![![1,0,0,0],v] = v 1)
    (hn : ∀ u : Fin 4 → ℝ, (∀ v : Fin 4 → ℝ, ω ![u,v] = 0) → u = 0) :
    let θ : Fin 4 → ℝ := ![1,0,0,0]
    let μ : Fin 4 → ℝ := ![0,1,0,0]
    let a : Fin 4 → ℝ := ![0,0,1,0]
    let b : Fin 4 → ℝ := ![0,0,0,1]
    let C₁ := ω ![μ,a]
    let C₂ := ω ![μ,b]
    let D := ω ![a,b]
    ω ![θ,μ] = 1 ∧ ω ![θ,a] = 0 ∧ ω ![θ,b] = 0 ∧ D ≠ 0 ∧
    (∀ u v : Fin 4 → ℝ, ω ![u,v] =
      (u 0 * v 1 - u 1 * v 0) + C₁ * (u 1 * v 2 - u 2 * v 1) +
      C₂ * (u 1 * v 3 - u 3 * v 1) + D * (u 2 * v 3 - u 3 * v 2)) ∧
    ∃ σ : (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ u v : Fin 2 → ℝ, σ ![u,v] = D * (u 0 * v 1 - u 1 * v 0)) ∧
      (∀ u v : Fin 3 → ℝ, ω ![![u 0,0,u 1,u 2],![v 0,0,v 1,v 2]] =
        σ ![![u 1,u 2],![v 1,v 2]]) ∧
      (∀ u : Fin 2 → ℝ, (∀ v : Fin 2 → ℝ, σ ![u,v] = 0) → u = 0) := by
  have eθ : axis (0 : Fin 4) = ![1,0,0,0] := funext (by intro i; fin_cases i <;> rfl)
  have eμ : axis (1 : Fin 4) = ![0,1,0,0] := funext (by intro i; fin_cases i <;> rfl)
  have ea : axis (2 : Fin 4) = ![0,0,1,0] := funext (by intro i; fin_cases i <;> rfl)
  have eb : axis (3 : Fin 4) = ![0,0,0,1] := funext (by intro i; fin_cases i <;> rfl)
  have hh : ∀ v : V 4, evaluate ω (axis 0) v = v 1 := by
    intro v
    simpa only [evaluate,eθ] using h v
  have ha := hamilton_coefficients ω hh
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∃ _ : Two 2, _
  refine ⟨?_,?_,?_,?_,?_,reducedAt ω,?_,?_,reducedAt_nondegenerate ω hh hn⟩
  · simpa only [evaluate,eθ,eμ] using ha.1
  · simpa only [evaluate,eθ,ea] using ha.2.1
  · simpa only [evaluate,eθ,eb] using ha.2.2
  · simpa only [transverse,evaluate,ea,eb] using transverse_ne_zero ω hh hn
  · intro u v
    simpa only [evaluate,coordinateWedge,mixed₁,mixed₂,transverse,eμ,ea,eb] using
      four_coordinate_normal_expression ω hh u v
  · intro u v
    simpa only [evaluate,transverse,ea,eb] using reducedAt_evaluate ω hh u v
  · intro u v
    have hj (w : V 3) : includeZero w = ![w 0,0,w 1,w 2] :=
      funext (by intro i; fin_cases i <;> rfl)
    have hp (w : V 3) : projectEta w = ![w 1,w 2] :=
      funext (by intro i; fin_cases i <;> rfl)
    have hc := congrArg (fun τ : Two 3 ↦ evaluate τ u v) (native_zero_level_pullback ω hh)
    change evaluate (ω.compContinuousLinearMap includeZero) u v =
      evaluate ((reducedAt ω).compContinuousLinearMap projectEta) u v at hc
    rw [evaluate_comp,evaluate_comp,hj,hj,hp,hp] at hc
    exact hc

#print axioms literal_circle_four_lowbrow_reduction

end CannasHarness.Ch23CircleFourCoordinateReductionRaw

