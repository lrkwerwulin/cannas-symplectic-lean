import CannasHarness.CodexAIGCChapter30NativeCircleTangentGenerator
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Haar averaging provides a positive-definite invariant inner
product on the actual tangent representation. For an invariant
real scalar product on the ambient model, its actual generator is
skew-adjoint by differentiating the invariance. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter MeasureTheory Function
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (a : NativeCircleAction E M) {p : M}

/-- Actual Haar mean of the scalar product pulled back along the
literal derivative representation. -/
def circleTangentHaarInner (p : M) (v w : E) : ℝ :=
  ∫ g : Circle, ⟪a.translateD g p v,a.translateD g p w⟫_ℝ ∂fixedPointCircleHaar

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem circleTangentHaarInner_integrable (hp : p ∈ a.fixedLocus) (v w : E) :
    Integrable (fun g : Circle => ⟪a.translateD g p v,a.translateD g p w⟫_ℝ) fixedPointCircleHaar := by
  have h := fixedPoint_tangent_apply_continuous a hp
  have hv : Continuous (fun g : Circle => a.translateD g p v) :=
    h.comp (continuous_id.prodMk continuous_const)
  have hw : Continuous (fun g : Circle => a.translateD g p w) :=
    h.comp (continuous_id.prodMk continuous_const)
  exact (continuous_inner.comp (hv.prodMk hw)).integrable_of_hasCompactSupport isClosed_closure.isCompact

theorem circleTangentHaarInner_pos (hp : p ∈ a.fixedLocus) {v : E} (hv : v ≠ 0) :
    0 < circleTangentHaarInner a p v v := by
  let f := fun g : Circle => ⟪a.translateD g p v,a.translateD g p v⟫_ℝ
  have hnv (g : Circle) : a.translateD g p v ≠ 0 := by
    intro hz
    have H := DFunLike.congr_fun (fixedPoint_tangent_inverse a hp g).1 v
    change a.translateD g⁻¹ p (a.translateD g p v) = v at H
    rw [hz,map_zero] at H
    exact hv H.symm
  have hpos (g : Circle) : 0 < f g := real_inner_self_pos.mpr (hnv g)
  have hS : Function.support f = univ := eq_univ_of_forall fun g => (hpos g).ne'
  unfold circleTangentHaarInner
  rw [integral_pos_iff_support_of_nonneg (fun g => (hpos g).le)
    (circleTangentHaarInner_integrable a hp v v),hS,fixedPointCircleHaar_univ]
  exact one_pos

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem circleTangentHaarInner_invariant (hp : p ∈ a.fixedLocus) (h : Circle) (v w : E) :
    circleTangentHaarInner a p (a.translateD h p v) (a.translateD h p w) =
      circleTangentHaarInner a p v w := by
  let f := fun g : Circle => ⟪a.translateD g p v,a.translateD g p w⟫_ℝ
  unfold circleTangentHaarInner
  calc
    _ = ∫ g : Circle, f (g*h) ∂fixedPointCircleHaar := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro g
      change ⟪a.translateD g p (a.translateD h p v),a.translateD g p (a.translateD h p w)⟫_ℝ =
        ⟪a.translateD (g*h) p v,a.translateD (g*h) p w⟫_ℝ
      rw [fixedPoint_tangent_mul a hp g h]
      rfl
    _ = _ := integral_mul_right_eq_self f h

/-- An actual positive definite invariant inner product core. This is
not installed as a conflicting norm on the existing model space. -/
@[implicit_reducible]
def circleTangentHaarInnerCore (hp : p ∈ a.fixedLocus) : InnerProductSpace.Core ℝ E where
  inner := circleTangentHaarInner a p
  conj_inner_symm v w := by
    change circleTangentHaarInner a p w v = circleTangentHaarInner a p v w
    exact integral_congr_ae (Eventually.of_forall fun g => real_inner_comm (a.translateD g p v) (a.translateD g p w))
  re_inner_nonneg v := integral_nonneg fun _ => real_inner_self_nonneg
  add_left v w u := by
    unfold circleTangentHaarInner
    simp only [map_add,inner_add_left]
    exact integral_add (circleTangentHaarInner_integrable a hp v u)
      (circleTangentHaarInner_integrable a hp w u)
  smul_left v w s := by
    unfold circleTangentHaarInner
    change (∫ g : Circle, ⟪a.translateD g p (s • v),a.translateD g p w⟫_ℝ
      ∂fixedPointCircleHaar) = s * (∫ g : Circle, ⟪a.translateD g p v,a.translateD g p w⟫_ℝ
      ∂fixedPointCircleHaar)
    simp_rw [map_smul,real_inner_smul_left,integral_const_mul]
  definite v hz := by
    by_contra h
    exact (circleTangentHaarInner_pos a hp h).ne' hz

/-- In any supplied genuinely invariant real inner-product model,
the actual generator is skew by the derivative of actual orthogonality. -/
theorem circleTangentGenerator_skew (hp : p ∈ a.fixedLocus)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ) (v w : E) :
    ⟪circleTangentGenerator a p v,w⟫_ℝ + ⟪v,circleTangentGenerator a p w⟫_ℝ = 0 := by
  let R := circleTangentTime a p
  let A := circleTangentGenerator a p
  have h0 : HasDerivAt R A 0 := (circleTangentTime_smooth a p hp).differentiable (by simp) 0 |>.hasDerivAt
  have hv : HasDerivAt (fun t => R t v) (A v) 0 := by
    simpa using h0.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hw : HasDerivAt (fun t => R t w) (A w) 0 := by
    simpa using h0.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have h := (hv.inner ℝ hw).deriv
  have he : (fun t => ⟪R t v,R t w⟫_ℝ) = fun _ : ℝ => ⟪v,w⟫_ℝ :=
    funext fun t => hmetric (Circle.exp t) v w
  rw [he,deriv_const] at h
  change 0 = ⟪circleTangentTime a p 0 v,A w⟫_ℝ + ⟪A v,circleTangentTime a p 0 w⟫_ℝ at h
  rw [circleTangentTime_zero a p] at h
  simpa [A,add_comm] using h.symm

end CannasHarness.Smooth.NativeCartanExcision
