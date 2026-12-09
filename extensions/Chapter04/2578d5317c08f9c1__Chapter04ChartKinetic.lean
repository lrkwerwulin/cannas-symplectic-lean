import CannasHarness.BookMetricChartCoefficients
import CannasHarness.Chapter04RegularizedAction
import CannasHarness.CannasSix.Ch19.EndpointFirstVariation
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The actual Riemannian kinetic density in a chart

Connect the canonical book metric and unit-interval velocity to the
verified D coordinate action. Prove the true density jointly smooth
and its actual vertical derivative exactly twice metric momentum.
No smooth coordinate metric is supplied as an extra assumption. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold BigOperators
open Set
open CannasHarness.Smooth.BookMetricChartCoefficients
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04RegularizedAction
open CannasHarness.CannasSix.Ch19

namespace CannasHarness.Smooth.Ch04ChartKinetic

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

/-- The old metric pulled back by the actual inverse chart derivative. -/
def chartMetricBilinear (g : SmoothRiemannianMetric E M) (p : M) (x : E) : LinearMap.BilinForm ℝ E :=
  let e := chartAt E p
  let D : E →L[ℝ] E := mfderiv IBase IBase e.symm x
  (g.metric (e.symm x)).bilinear.compl₁₂ D.toLinearMap D.toLinearMap

private theorem chartMetricBilinear_symm (g : SmoothRiemannianMetric E M) (p : M) (x u v : E) :
    chartMetricBilinear g p x u v = chartMetricBilinear g p x v u :=
  (g.metric ((chartAt E p).symm x)).symmetric _ _

/-- The book's kinetic Lagrangian in a fixed Riemannian chart. -/
def chartKineticEnergy (g : SmoothRiemannianMetric E M) (p : M) (q : E × E) : ℝ :=
  chartMetricBilinear g p q.1 q.2 q.2

/-- The D coordinate action really is the native Riemannian action of
the inverse-chart image. The genuine within derivative chain rule is
used on the entire closed interval. -/
theorem chartKinetic_action_eq_native (g : SmoothRiemannianMetric E M) (p : M)
    (gamma : ℝ → E) {a b : ℝ} (hab : a < b)
    (hGamma : ContDiffOn ℝ ∞ gamma (Icc a b))
    (hMap : MapsTo gamma (Icc a b) (chartAt E p).target) :
    action (chartKineticEnergy g p) gamma a b =
      intervalAction g.metric ((chartAt E p).symm ∘ gamma) a b := by
  let e := chartAt E p
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  have hSymm : MDifferentiableAt IBase IBase e.symm (gamma t) :=
    ((mdifferentiable_chart (I := IBase) p).symm).mdifferentiableAt (hMap ht)
  have hCoord : MDifferentiableWithinAt IReal IBase gamma (Icc a b) t :=
    ((hGamma t ht).differentiableWithinAt (by simp)).mdifferentiableWithinAt
  let K : E →L[ℝ] E := mfderiv IBase IBase e.symm (gamma t)
  have hComp : (mfderivWithin IReal IBase (e.symm ∘ gamma) (Icc a b) t : ℝ →L[ℝ] E) =
      K.comp (mfderivWithin IReal IBase gamma (Icc a b) t) :=
    mfderiv_comp_mfderivWithin t hSymm hCoord ((uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt)
  have hModel : (mfderivWithin IReal IBase gamma (Icc a b) t : ℝ →L[ℝ] E) =
      fderivWithin ℝ gamma (Icc a b) t := mfderivWithin_eq_fderivWithin
  have hEval : (mfderivWithin IReal IBase gamma (Icc a b) t : ℝ →L[ℝ] E) (1 : ℝ) =
      derivWithin gamma (Icc a b) t :=
    (congrArg (fun D : ℝ →L[ℝ] E ↦ D (1 : ℝ)) hModel).trans fderivWithin_derivWithin
  let w : E := K (derivWithin gamma (Icc a b) t)
  have hVel : intervalVelocity (E := E) (e.symm ∘ gamma) a b t = w :=
    (congrArg (fun D : ℝ →L[ℝ] E ↦ D (1 : ℝ)) hComp).trans (congrArg K hEval)
  let q := e.symm (gamma t)
  let G : LinearMap.BilinForm ℝ E := (g.metric q).bilinear
  have hw : 0 ≤ G w w := by
    by_cases hzero : w = 0
    · rw [hzero]
      simp
    · exact ((g.metric q).positive w hzero).le
  change G w w =
    (Real.sqrt (G (intervalVelocity (E := E) (e.symm ∘ gamma) a b t)
      (intervalVelocity (E := E) (e.symm ∘ gamma) a b t))) ^ 2
  rw [hVel,Real.sq_sqrt hw]

variable [FiniteDimensional ℝ E]

/-- A genuine algebraic bilinear form in the finite-dimensional model
can be regarded as a continuous linear map into the continuous dual. -/
def continuousBilin (B : LinearMap.BilinForm ℝ E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let j (v : E) : E →L[ℝ] ℝ := ⟨B v,(B v).continuous_of_finiteDimensional⟩
  let L : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := j
      map_add' := fun u v ↦ by
        ext w : 1
        exact LinearMap.map_add₂ B u v w
      map_smul' := fun r v ↦ by
        ext w : 1
        exact LinearMap.map_smul₂ B r v w }
  ⟨L,L.continuous_of_finiteDimensional⟩

/-- Metric momentum in fixed chart coordinates. -/
def chartMomentum (g : SmoothRiemannianMetric E M) (p : M) (x v : E) : E →L[ℝ] ℝ :=
  continuousBilin (chartMetricBilinear g p x) v

/-- Differentiate the exact quadratic Lagrangian in the velocity.
No identification of derivatives or momentum is assumed. -/
theorem velocityPartial_chartKineticEnergy (g : SmoothRiemannianMetric E M) (p : M) (x v : E) :
    velocityPartial (chartKineticEnergy g p) (x,v) = (2 : ℝ) • chartMomentum g p x v := by
  let B := chartMetricBilinear g p x
  let L := continuousBilin B
  have h := (L.hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)
  calc
    _ = (L v).comp (ContinuousLinearMap.id ℝ E) + L.flip v := h.fderiv
    _ = _ := by
      ext w : 1
      change B v w + B w v = 2 * B v w
      have hs : B w v = B v w := chartMetricBilinear_symm g p x w v
      rw [hs,two_mul]

/-- Fixed-coefficient smoothness from C gives the joint actual kinetic
smoothness by finite-basis expansion on the real chart. -/
theorem chartKineticEnergy_smooth [T2Space M] (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (chartKineticEnergy g p) ((chartAt E p).target ×ˢ (univ : Set E)) := by
  let S := (chartAt E p).target ×ˢ (univ : Set E)
  let b := Module.finBasis ℝ E
  let coord (i : Fin (Module.finrank ℝ E)) (q : E × E) : ℝ := b.repr q.2 i
  let C (i j : Fin (Module.finrank ℝ E)) (q : E × E) : ℝ := chartMetricBilinear g p q.1 (b i) (b j)
  have hcoord (i : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (coord i) S := by
    let L : E →L[ℝ] ℝ := ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
    exact L.contDiff.fun_comp_contDiffOn contDiffOn_snd
  have hC (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (C i j) S := by
    have hB : ContDiffOn ℝ ∞ (fun x : E ↦ chartMetricBilinear g p x (b i) (b j))
        (chartAt E p).target := metricChartEval_smooth g p (b i) (b j)
    change ContDiffOn ℝ ∞ ((fun x : E ↦ chartMetricBilinear g p x (b i) (b j)) ∘ Prod.fst) S
    exact hB.comp contDiffOn_fst (fun _ hz ↦ hz.1)
  let H (q : E × E) := ∑ i, ∑ j, coord i q * coord j q * C i j q
  have hH : ContDiffOn ℝ ∞ H S :=
    ContDiffOn.sum (fun i _ ↦ ContDiffOn.sum (fun j _ ↦ ((hcoord i).mul (hcoord j)).mul (hC i j)))
  refine hH.congr ?_
  intro z _
  let B := chartMetricBilinear g p z.1
  have hsum : (∑ i, coord i z • b i) = z.2 := b.sum_repr z.2
  calc
    _ = B (∑ i, coord i z • b i) (∑ j, coord j z • b j) :=
      congrArg₂ (fun u v : E ↦ B u v) hsum.symm hsum.symm
    _ = _ := by
      change B (∑ i, coord i z • b i) (∑ j, coord j z • b j) =
        ∑ i, ∑ j, coord i z * coord j z * B (b i) (b j)
      rw [LinearMap.map_sum₂]
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.map_smul₂,map_sum]
      simp only [map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]

end CannasHarness.Smooth.Ch04ChartKinetic
