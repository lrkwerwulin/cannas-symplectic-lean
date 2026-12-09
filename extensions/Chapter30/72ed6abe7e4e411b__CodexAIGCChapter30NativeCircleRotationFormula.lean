import CannasHarness.CodexAIGCChapter30NativeCircleTangentMetric

/-! Real integer-frequency formulas on an actual generator plane:
no character decomposition is assumed to convert real angular
velocities into integer weights. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

section Normed

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (a : NativeCircleAction E M) {p : M}

theorem circleTangentTime_hasDerivAt_apply (hp : p ∈ a.fixedLocus) (v : E) (t : ℝ) :
    HasDerivAt (fun s => circleTangentTime a p s v)
      (circleTangentTime a p t (circleTangentGenerator a p v)) t := by
  simpa using (circleTangentTime_hasDerivAt a p hp t).clm_apply (hasDerivAt_const t v)

/-- A genuine real rotation on a pair of vectors with the stated
generator equations. The equations are differentiated from the
literal action and solved with a zero-derivative rotating frame. -/
theorem circleTangentTime_rotation (hp : p ∈ a.fixedLocus) {b : ℝ} {v w : E}
    (hv : circleTangentGenerator a p v = b • w)
    (hw : circleTangentGenerator a p w = (-b) • v) (t : ℝ) :
    circleTangentTime a p t v =
      Real.cos (b*t) • v + Real.sin (b*t) • w ∧
    circleTangentTime a p t w =
      (- Real.sin (b*t)) • v + Real.cos (b*t) • w := by
  let C := fun x : ℝ => Real.cos (b*x)
  let S := fun x : ℝ => Real.sin (b*x)
  let P := fun x : ℝ => circleTangentTime a p x v
  let Q := fun x : ℝ => circleTangentTime a p x w
  have hC (x : ℝ) : HasDerivAt C (- (b * S x)) x := by
    have H := (Real.hasDerivAt_cos (b*x)).comp x ((hasDerivAt_id x).const_mul b)
    simpa [C,S,Function.comp_def,mul_comm] using H
  have hS (x : ℝ) : HasDerivAt S (b * C x) x := by
    have H := (Real.hasDerivAt_sin (b*x)).comp x ((hasDerivAt_id x).const_mul b)
    simpa [C,S,Function.comp_def,mul_comm] using H
  have hP (x : ℝ) : HasDerivAt P (b • Q x) x := by
    have H := circleTangentTime_hasDerivAt_apply a hp v x
    rw [hv,map_smul] at H
    exact H
  have hQ (x : ℝ) : HasDerivAt Q ((-b) • P x) x := by
    have H := circleTangentTime_hasDerivAt_apply a hp w x
    rw [hw,map_smul] at H
    exact H
  let U := fun x => C x • P x - S x • Q x
  let V := fun x => S x • P x + C x • Q x
  have hU (x : ℝ) : HasDerivAt U 0 x := by
    have H := ((hC x).smul (hP x)).sub ((hS x).smul (hQ x))
    change HasDerivAt U
      (C x • (b • Q x) + (- (b * S x)) • P x -
        (S x • ((-b) • P x) + (b * C x) • Q x)) x at H
    rw [show C x • (b • Q x) + (-(b * S x)) • P x -
        (S x • ((-b) • P x) + (b * C x) • Q x) = (0 : E) by module] at H
    exact H
  have hV (x : ℝ) : HasDerivAt V 0 x := by
    have H := ((hS x).smul (hP x)).add ((hC x).smul (hQ x))
    change HasDerivAt V
      (S x • (b • Q x) + (b * C x) • P x +
        (C x • ((-b) • P x) + (- (b * S x)) • Q x)) x at H
    rw [show S x • (b • Q x) + (b * C x) • P x +
        (C x • ((-b) • P x) + (-(b * S x)) • Q x) = (0 : E) by module] at H
    exact H
  have hU' : U t = v := by
    have H := is_const_of_deriv_eq_zero (fun x => (hU x).differentiableAt) (fun x => (hU x).deriv) t 0
    simpa [U,C,S,P,Q,circleTangentTime_zero a p] using H
  have hV' : V t = w := by
    have H := is_const_of_deriv_eq_zero (fun x => (hV x).differentiableAt) (fun x => (hV x).deriv) t 0
    simpa [V,C,S,P,Q,circleTangentTime_zero a p] using H
  have hc : C t*C t + S t*S t = 1 := by
    simpa [C,S,pow_two,add_comm] using Real.sin_sq_add_cos_sq (b*t)
  refine ⟨?_,?_⟩
  · change P t = C t • v + S t • w
    rw [← hU',← hV']
    calc
      P t = (C t * C t + S t * S t) • P t := by rw [hc,one_smul]
      _ = _ := by dsimp only [U,V]; module
  · change Q t = (-S t) • v + C t • w
    rw [← hU',← hV']
    calc
      Q t = (C t * C t + S t * S t) • Q t := by rw [hc,one_smul]
      _ = _ := by dsimp only [U,V]; module

end Normed

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (a : NativeCircleAction E M) {p : M}

/-- In the genuine radian convention the rotation rate of an actual
orthonormal plane is integral, by the 2π period of the literal circle. -/
theorem circleTangentTime_rotation_rate_integer
    (hp : p ∈ a.fixedLocus) {b : ℝ} {v w : E}
    (hu : ⟪v,v⟫_ℝ = 1) (huw : ⟪w,v⟫_ℝ = 0)
    (hv : circleTangentGenerator a p v = b • w)
    (hw : circleTangentGenerator a p w = (-b) • v) :
    ∃ k : ℤ, (k : ℝ) = b := by
  have h := (circleTangentTime_rotation a hp hv hw (2 * Real.pi)).1
  rw [circleTangentTime,Circle.exp_two_pi,fixedPoint_tangent_unit a p] at h
  have H := congrArg (fun x => ⟪x,v⟫_ℝ) h
  simp only [id_apply,inner_add_left,real_inner_smul_left,hu,huw,mul_one,mul_zero,add_zero] at H
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).1 H.symm
  exact ⟨k,(mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)) hk⟩

end CannasHarness.Smooth.NativeCartanExcision
