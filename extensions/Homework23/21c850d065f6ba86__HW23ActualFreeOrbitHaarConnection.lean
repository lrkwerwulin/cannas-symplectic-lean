import CannasHarness.HW23ActualNormalizedHaarConnection
import CannasHarness.Chapter27NativeCriticalFixedCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! No supplied nonvanishing: use the exact verified zero-derivative
native manifold lemma on the actual radian orbit. The resulting covector
is globally smooth, normalized and invariant for the original free action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 65000
noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth Smooth.Ch27GeneralConvexity

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "TB" => TangentBundle IM M
local notation "X" => circleOrbitField IM M

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem hw23ActualRadianOrbitField_zero_fixes
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (p : M) (h0 : X p = 0) (g : Circle) : g • p = p := by
  let f : ℝ → M := fun t => Circle.exp t • p
  have hf : ContMDiff IR IM ∞ f :=
    (hw23StockCircle_time_smooth h).comp (contMDiff_id.prodMk (contMDiff_const (c := p)))
  let J : ℝ →L[ℝ] E := mfderiv IR IM f 0
  have hJ : J = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change J v = 0
    calc
      J v = J (v • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = v • J 1 := J.map_smul v 1
      _ = 0 := by change v • X p = 0; rw [h0,smul_zero]
  have hz (t : ℝ) : (show ℝ →L[ℝ] E from mfderiv IR IM f t) = 0 := by
    let T : ℝ → ℝ := fun s => s+t
    let A : M → M := fun p => Circle.exp t • p
    have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).add_const t
    have hT0 : T 0 = t := zero_add t
    have hT' : (show ℝ →L[ℝ] ℝ from mfderiv IR IR T 0) = ContinuousLinearMap.id ℝ ℝ :=
      hT.hasMFDerivAt.mfderiv
    have hA : ContMDiff IM IM ∞ A := hw23StockCircle_element_smooth h (Circle.exp t)
    have he : f ∘ T = A ∘ f := by
      funext s
      change Circle.exp (s+t) • p = Circle.exp t • (Circle.exp s • p)
      rw [add_comm s t,Circle.exp_add,mul_smul]
    let DD (b : ℝ → M) (s : ℝ) : ℝ →L[ℝ] E := mfderiv IR IM b s
    let TT : ℝ →L[ℝ] ℝ := mfderiv IR IR T 0
    let AA : E →L[ℝ] E := mfderiv IM IM A (f 0)
    have l : DD (f ∘ T) 0 = (DD f (T 0)).comp TT :=
      mfderiv_comp (0:ℝ) (hf.mdifferentiableAt (by simp)) hT.hasMFDerivAt.mdifferentiableAt
    have r : DD (A ∘ f) 0 = AA.comp J :=
      mfderiv_comp (0:ℝ) (hA.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    change DD f t = 0
    calc
      DD f t = DD f (T 0) := congrArg (DD f) hT0.symm
      _ = (DD f (T 0)).comp TT := by
        have heq : TT = ContinuousLinearMap.id ℝ ℝ := hT'
        rw [heq,ContinuousLinearMap.comp_id]
      _ = DD (f ∘ T) 0 := l.symm
      _ = DD (A ∘ f) 0 := congrArg (fun b : ℝ → M => DD b 0) he
      _ = AA.comp J := r
      _ = AA.comp 0 := congrArg AA.comp hJ
      _ = 0 := ContinuousLinearMap.comp_zero _
  have hc := native_zero_derivative_locallyConstant f hf hz
  obtain ⟨t,rfl⟩ := Circle.exp_surjective g
  change f t = p
  exact (hc.apply_eq_of_preconnectedSpace t 0).trans (by simp [f])

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem hw23ActualRadianOrbitField_ne_zero_of_free
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (p : M) (hf : ∀ g : Circle, g • p = p → g = 1) : X p ≠ 0 := by
  intro hz
  have he : (-1 : Circle) = 1 := hf _ (hw23ActualRadianOrbitField_zero_fixes h p hz _)
  have hC := congrArg (fun z : Circle => (z : ℂ)) he
  change (-1:ℂ) = 1 at hC
  norm_num at hC

theorem hw23ActualFreeHaarConnection_smooth
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (hf : ∀ (g : Circle) (p : M), g • p = p → g = 1) :
    ContMDiff (IM).tangent IR ∞
      (fun x : TB => hw23NormalizedMetricCovector (hw23CircleHaarMetric h G) x.proj x.2) := by
  apply contMDiffOn_univ.mp
  exact (hw23NormalizedMetricCovector_smoothOn (hw23CircleHaarMetric h G)
    (hw23StockCircle_time_smooth h)).mono
      (fun x _ => hw23ActualRadianOrbitField_ne_zero_of_free h x.proj (fun g => hf g x.proj))

theorem hw23ActualFreeHaarConnection_normalized
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (hf : ∀ (g : Circle) (p : M), g • p = p → g = 1) (p : M) :
    hw23NormalizedMetricCovector (hw23CircleHaarMetric h G) p (X p) = 1 :=
  hw23NormalizedMetricCovector_at_generator (hw23CircleHaarMetric h G) p
    (hw23ActualRadianOrbitField_ne_zero_of_free h p (fun g => hf g p))

#print axioms hw23ActualRadianOrbitField_zero_fixes
#print axioms hw23ActualRadianOrbitField_ne_zero_of_free
#print axioms hw23ActualFreeHaarConnection_smooth
#print axioms hw23ActualFreeHaarConnection_normalized

end CannasHarness.HW23
