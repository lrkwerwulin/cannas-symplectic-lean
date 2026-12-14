import CannasHarness.Chapter11ActualContinuousMeshRefinement
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! On finite-dimensional parameter space, the same equal-mesh
limit is smooth when the actual joint integrand is smooth. For each
order, uniform convergence of the true derivative averages is proved
again in the correct next continuous-linear-map norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualRadialMesh
open Set Filter
open scoped Topology ContDiff BigOperators

universe u
variable {V E : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def jointMeshSpatialDerivative (F : V × ℝ → E) (z : V × ℝ) : V →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ V ℝ)

theorem actual_spatial_slice_hasFDerivAt {F : V × ℝ → E}
    {x : V} {t : ℝ} (hF : DifferentiableAt ℝ F (x,t)) :
    HasFDerivAt (fun y => F (y,t)) (jointMeshSpatialDerivative F (x,t)) x := by
  have hJ : HasFDerivAt (fun y : V => (y,t)) (ContinuousLinearMap.inl ℝ V ℝ) x := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ V ℝ).hasFDerivAt (x := x)).add_const ((0 : V),t)
  exact hF.hasFDerivAt.comp x hJ

theorem actual_jointMeshSpatialDerivative_contDiff {k k' : ℕ∞ω}
    {F : V × ℝ → E} (hF : ContDiff ℝ k' F) (hk : k+1 ≤ k') :
    ContDiff ℝ k (jointMeshSpatialDerivative F) := by
  let J := ContinuousLinearMap.inl ℝ V ℝ
  exact ((ContinuousLinearMap.compL ℝ V (V × ℝ) E).flip J).contDiff.comp (hF.fderiv_right hk)

theorem actual_finite_mesh_has_true_spatial_derivative {F : V × ℝ → E}
    (hF : Differentiable ℝ F) (N : ℕ) (x : V) :
    HasFDerivAt (fun y => meshAverage (fun t => F (y,t)) N)
      (meshAverage (fun t => jointMeshSpatialDerivative F (x,t)) N) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.range N)
    (fun i _ => actual_spatial_slice_hasFDerivAt (hF (x,meshPoint N i)))).const_smul _

variable [FiniteDimensional ℝ V] [CompleteSpace E]

theorem actual_joint_mesh_limit_continuous {F : V × ℝ → E} (hF : Continuous F) :
    Continuous (jointMeshLimit F) := by
  rw [continuous_iff_continuousAt]
  intro x
  let K := Metric.closedBall x 1
  let B := Metric.ball x 1
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hK : IsCompact K := isCompact_closedBall _ _
  have hu := (actual_joint_mesh_limit_uniform_on_compact hK hF.continuousOn).mono hBK
  have hfn (n : ℕ) : Continuous (fun y => meshAverage (fun t => F (y,t)) (n+1)) := by
    unfold meshAverage
    exact (continuous_finsetSum _ fun i _ =>
      hF.comp (continuous_id.prodMk continuous_const)).const_smul _
  exact (hu.continuousOn (Eventually.of_forall fun n => (hfn n).continuousOn).frequently).continuousAt
    (Metric.ball_mem_nhds _ zero_lt_one)

theorem actual_joint_mesh_limit_has_true_spatial_derivative {F : V × ℝ → E}
    (hF : Differentiable ℝ F) (hD : Continuous (jointMeshSpatialDerivative F)) (x : V) :
    HasFDerivAt (jointMeshLimit F) (jointMeshLimit (jointMeshSpatialDerivative F) x) x := by
  let K := Metric.closedBall x 1
  let B := Metric.ball x 1
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvalues := (actual_joint_mesh_limit_uniform_on_compact hK hF.continuous.continuousOn).mono hBK
  have hderivs := (actual_joint_mesh_limit_uniform_on_compact hK hD.continuousOn).mono hBK
  exact hasFDerivAt_of_tendstoUniformlyOn (s := B) Metric.isOpen_ball hderivs
    (fun n y _ => actual_finite_mesh_has_true_spatial_derivative hF (n+1) y)
    (fun y hy => hvalues.tendsto_at hy) (Metric.mem_ball_self zero_lt_one)

theorem actual_joint_mesh_limit_contDiff_nat (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {F : V × ℝ → G}, ContDiff ℝ n F → ContDiff ℝ n (jointMeshLimit F) := by
  induction n with
  | zero =>
    intro G _ _ _ F hF
    exact contDiff_zero.2 (actual_joint_mesh_limit_continuous (contDiff_zero.1 hF))
  | succ n ih =>
    intro G _ _ _ F hF
    have hF' : ContDiff ℝ ((n : ℕ∞ω)+1) F := by simpa only [Nat.cast_succ] using hF
    have hD : ContDiff ℝ n (jointMeshSpatialDerivative F) :=
      actual_jointMeshSpatialDerivative_contDiff hF' le_rfl
    have hdF : Differentiable ℝ F := hF'.differentiable (by positivity)
    have hD' : ∀ x, HasFDerivAt (jointMeshLimit F)
        (jointMeshLimit (jointMeshSpatialDerivative F) x) x :=
      actual_joint_mesh_limit_has_true_spatial_derivative hdF hD.continuous
    have heq : fderiv ℝ (jointMeshLimit F) = jointMeshLimit (jointMeshSpatialDerivative F) :=
      funext fun x => (hD' x).fderiv
    have hout : ContDiff ℝ ((n : ℕ∞ω)+1) (jointMeshLimit F) :=
      contDiff_succ_iff_fderiv.2 ⟨fun x => (hD' x).differentiableAt,
        fun hn => (by simp at hn),heq.symm ▸ ih hD⟩
    simpa only [Nat.cast_succ] using hout

theorem actual_joint_mesh_limit_smooth {F : V × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (jointMeshLimit F) :=
  contDiff_infty.2 fun n => actual_joint_mesh_limit_contDiff_nat n (contDiff_infty.1 hF n)

#print axioms actual_spatial_slice_hasFDerivAt
#print axioms actual_jointMeshSpatialDerivative_contDiff
#print axioms actual_finite_mesh_has_true_spatial_derivative
#print axioms actual_joint_mesh_limit_continuous
#print axioms actual_joint_mesh_limit_has_true_spatial_derivative
#print axioms actual_joint_mesh_limit_contDiff_nat
#print axioms actual_joint_mesh_limit_smooth
end CannasHarness.Smooth.Ch11ActualRadialMesh
