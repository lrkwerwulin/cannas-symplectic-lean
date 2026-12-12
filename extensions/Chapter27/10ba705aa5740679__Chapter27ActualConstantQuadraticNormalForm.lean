import CannasHarness.Chapter27ActualNonlinearCongruenceChart
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch27NonlinearNormal
open Ch27Congruence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance constantNormalOperatorGroup {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance constantNormalOperatorSpace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] in
/-- Actual constancy on a CONSTRUCTED fixed-direction ball, from the
true original derivative zero there. No constancy/ball witness input. -/
theorem exists_actual_fixed_ball_constant (U : Set E) (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (F : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hc : ∀ x : F, (x : E) ∈ U → fderiv ℝ f (x : E) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : F) r, (x : E) ∈ U ∧ f (x : E) = f 0 := by
  let UF := F.subtypeL ⁻¹' U
  have hUF : IsOpen UF := hU.preimage F.subtypeL.continuous
  have hUF0 : (0 : F) ∈ UF := h0
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hUF 0 hUF0
  let fF : F → ℝ := fun x => f (x : E)
  have hD (x : F) (hx : x ∈ UF) : HasFDerivAt fF (0 : F →L[ℝ] ℝ) x := by
    have ho : HasFDerivAt f (0 : E →L[ℝ] ℝ) (x : E) := by
      have hd := (((hf _ hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      change HasFDerivAt f (fderiv ℝ f (x : E)) (x : E) at hd
      rw [hc x hx] at hd
      exact hd
    simpa only [ContinuousLinearMap.zero_comp] using! ho.comp x F.subtypeL.hasFDerivAt
  refine ⟨r,hr,?_⟩
  intro x hx
  refine ⟨hsub hx,?_⟩
  have heq : fF x = fF 0 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (0 : F) r).isPreconnected
    (fun y hy => (hD y (hsub hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => (hD y (hsub hy)).fderiv) hx (mem_ball_self hr)
  exact heq

/-- TRUE nonlinear constant-quadratic normal form on fixed/normal
variables, from the ACTUAL original f, its TRUE derivative on F and true
normal Hessian nondegeneracy. Constructs Taylor coefficient, selector,
actual chart and inverse, fixed-direction constant ball and identity
native derivative. No Taylor formula/constancy/chart/selector witness.
The ambient realization of F+N as all of E is NOT assumed or claimed. -/
theorem exists_actual_constant_quadratic_normal_chart
    (U : Set E) (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (F N : Submodule ℝ E) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hc : ∀ x : F, (x : E) ∈ U → fderiv ℝ f (x : E) = 0)
    (hND : ∀ u : N, (∀ v : N, fderiv ℝ (fderiv ℝ f) 0 (u : E) (v : E) = 0) → u = 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ ball (0 : F) r, (x : E) ∈ U ∧ f (x : E) = f 0) ∧
      ∃ S : symmetricBilinears (E := N) → N →L[ℝ] N,
        S (actualNormalTaylorCoefficient F N f 0) = ContinuousLinearMap.id ℝ N ∧
        ∃ e : OpenPartialHomeomorph (F × N) (F × N),
          0 ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ normalTaylorDomain U F N ∧
          ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
          ContDiffOn ℝ ∞ (fun q => S (actualNormalTaylorCoefficient F N f q)) e.source ∧
          EqOn e (fun q => (q.1,S (actualNormalTaylorCoefficient F N f q) q.2)) e.source ∧
          HasFDerivAt (e : F × N → F × N) (ContinuousLinearMap.id ℝ (F × N)) 0 ∧
          (∀ q ∈ e.source, (e q).1 = q.1) ∧
          (∀ q ∈ e.source, (e q).2 = 0 ↔ q.2 = 0) ∧
          ∀ q ∈ e.source,
            f ((q.1 : E)+(q.2 : E)) = f 0 + (1/2 : ℝ) *
              fderiv ℝ (fderiv ℝ f) 0 ((e q).2 : E) ((e q).2 : E) := by
  obtain ⟨r,hr,hconst⟩ := exists_actual_fixed_ball_constant U hU h0 F f hf hc
  let O := normalTaylorDomain U F N ∩ (Prod.fst : F × N → F) ⁻¹' ball 0 r
  have hO : IsOpen O := (normalTaylorDomain_open U hU F N).inter
    (Metric.isOpen_ball.preimage continuous_fst)
  have hO0 : (0 : F × N) ∈ O := ⟨zero_mem_normalTaylorDomain U h0 F N,mem_ball_self hr⟩
  let A := actualNormalTaylorCoefficient F N f
  have hA : ContDiffOn ℝ ∞ A O :=
    (actualNormalTaylorCoefficient_contDiffOn U hU F N f hf).mono (fun _ h => h.1)
  have hNDA (u : N) (hu : ∀ v : N, (A 0 : N →L[ℝ] N →L[ℝ] ℝ) u v = 0) : u = 0 := by
    apply hND u
    intro v
    have hh := hu v
    rw [actualNormalTaylorCoefficient_zero_apply U hU h0 F N f hf] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  obtain ⟨S,hS0,e,he0,heZ,hes,he,hi,hSA,heq,hD,hfst,hzero,hQ⟩ :=
    exists_actual_nonlinear_congruence_chart O hO hO0 A hA hNDA
  refine ⟨r,hr,hconst,S,hS0,e,he0,heZ,(fun _ h => (hes h).1),he,hi,hSA,heq,hD,hfst,hzero,?_⟩
  intro q hq
  have hqo := hes hq
  have hb := (hconst q.1 hqo.2).2
  have hrep := actualNormalTaylorCoefficient_represents U hU F N f hf q hqo.1
    (hc q.1 (hconst q.1 hqo.2).1)
  have hbase := actualNormalTaylorCoefficient_zero_apply U hU h0 F N f hf (e q).2 (e q).2
  have hquad := hQ q hq
  linarith

#print axioms exists_actual_fixed_ball_constant
#print axioms exists_actual_constant_quadratic_normal_chart
end CannasHarness.Smooth.Ch27NonlinearNormal
