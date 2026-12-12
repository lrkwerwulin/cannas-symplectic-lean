import CannasHarness.Chapter06ConvexNormalRefinement
import CannasHarness.Chapter09GeneralNormalAdditionGerm
import CannasHarness.Chapter09CompactLagrangianTube
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Smooth.Ch06EuclideanNormalGeometry
variable {E F N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The actual standard Euclidean metric, not an arbitrary tubular metric. -/
def euclideanMetric : SmoothRiemannianMetric E E where
  metric := fun _ => {
    bilinear := innerₗ E
    symmetric := by
      intro u v
      change inner ℝ (show E from u) (show E from v) = inner ℝ (show E from v) (show E from u)
      exact real_inner_comm (show E from v) (show E from u)
    positive := by
      intro v hv
      change 0 < inner ℝ (show E from v) (show E from v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv) }
  smooth := by
    intro X
    have hV : ContDiff ℝ ∞ (fun p : E => (X.atPoint p : E)) :=
      ((contMDiff_snd_tangentBundle_modelSpace E IE).comp X.smooth).contDiff
    exact (hV.inner ℝ hV).contMDiff

omit [FiniteDimensional ℝ E] in
theorem euclideanMetric_apply (p u v : E) :
    ((euclideanMetric (E := E)).metric p).bilinear u v = inner ℝ u v := rfl

/-- The literal normal addition of the printed Euclidean proof. -/
def euclideanAddition (z : TangentBundle IE E) : E := z.proj + (show E from z.snd)

omit [FiniteDimensional ℝ E] in
theorem euclideanAddition_smooth : ContMDiff (IE).tangent IE ∞ (euclideanAddition (E := E)) := by
  have hb : ContMDiff (IE).tangent IE ∞ (fun z : TangentBundle IE E => z.proj) :=
    contMDiff_proj (TangentSpace IE)
  exact hb.add (contMDiff_snd_tangentBundle_modelSpace E IE)

omit [FiniteDimensional ℝ E] in
theorem euclideanAddition_zero (p : E) :
    euclideanAddition (⟨p,0⟩ : TangentBundle IE E) = p := add_zero p

omit [FiniteDimensional ℝ E] in
theorem euclideanAddition_vertical (p : E) : HasMFDerivAt IE IE
    (fun v : E => euclideanAddition (⟨p,v⟩ : TangentBundle IE E)) 0
      (ContinuousLinearMap.id ℝ E) := by
  have h : HasFDerivAt (fun v : E => p+v) (ContinuousLinearMap.id ℝ E) 0 := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) p (0:E)).add (hasFDerivAt_id (𝕜 := ℝ) (0:E))
    exact hh.congr_fderiv (zero_add (ContinuousLinearMap.id ℝ E))
  exact h.hasMFDerivAt

def normalExp (S : ClosedSubmanifold F N E E)
    (n : OrthogonalNormalBundle S (euclideanMetric (E := E))) : E :=
  S.inclusion n.1.1 + (show E from n.1.2.snd)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normalExp_addition (S : ClosedSubmanifold F N E E) :
    normalExp S = Ch09GeneralNormalAdditionGerm.addition S euclideanMetric euclideanAddition := by
  funext n
  change S.inclusion n.1.1 + (show E from n.1.2.snd) = n.1.2.proj + (show E from n.1.2.snd)
  rw [n.2.1]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normalExp_zero (S : ClosedSubmanifold F N E E) (p : N) :
    normalExp S (orthogonalNormalPoint p 0) = S.inclusion p := add_zero _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normal_lengthSq (S : ClosedSubmanifold F N E E)
    (n : OrthogonalNormalBundle S (euclideanMetric (E := E))) :
    Ch06NativeNormalQuadratic.lengthSq S euclideanMetric n = ‖(show E from n.1.2.snd)‖ ^ 2 := by
  change inner ℝ (show E from n.1.2.snd) n.1.2.snd = _
  exact real_inner_self_eq_norm_sq _

theorem normalExp_local_zero (S : ClosedSubmanifold F N E E) (p : N) :
    letI := Ch09GeneralNormalAtlas.nativeAtlas S euclideanMetric
    IsLocalDiffeomorphAt IE IE ∞ (normalExp S) (orthogonalNormalPoint p 0) := by
  rw [normalExp_addition]
  exact Ch09GeneralNormalAdditionGerm.isLocalDiffeomorphAt_zero S euclideanMetric
    euclideanAddition univ isOpen_univ (euclideanAddition_smooth.contMDiffOn)
      (fun _ => mem_univ _) euclideanAddition_zero p (euclideanAddition_vertical _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A true distance minimizer satisfies the actual normal condition;
Fermat is applied in the original native chart, with no assumed normality. -/
theorem minimizer_normal (S : ClosedSubmanifold F N E E) (p : E) (q : N)
    (hq : ∀ r : N, dist p (S.inclusion q) ≤ dist p (S.inclusion r)) :
    p - S.inclusion q ∈ orthogonalNormalFiber S euclideanMetric q := by
  let c := chartAt F q
  let f : F → E := fun y => p - S.inclusion (c.symm y)
  have hMin : IsMinOn (fun y : F => ‖f y‖ ^ 2) univ (c q) := by
    intro y _
    change ‖p-S.inclusion (c.symm (c q))‖^2 ≤ ‖p-S.inclusion (c.symm y)‖^2
    rw [c.left_inv (mem_chart_source F q)]
    have h := hq (c.symm y)
    simpa only [dist_eq_norm] using (sq_le_sq₀ (dist_nonneg : 0≤dist p (S.inclusion q))
      (dist_nonneg : 0≤dist p (S.inclusion (c.symm y)))).mpr h
  have hcs := (mdifferentiable_chart (I := IF) q).symm
  have hc := hcs.mdifferentiableAt (mem_chart_target F q)
  have hi := S.closedEmbedding.1.1.contMDiffAt (x := c.symm (c q)) |>.mdifferentiableAt (by simp)
  have hD := hi.hasMFDerivAt.comp (c q) hc.hasMFDerivAt
  let Di : F →L[ℝ] E := mfderiv IF IE S.inclusion (c.symm (c q))
  let Dc : F →L[ℝ] F := mfderiv IF IF c.symm (c q)
  have hD' : HasFDerivAt (S.inclusion ∘ c.symm) (Di.comp Dc) (c q) := hD.hasFDerivAt
  have hF : HasFDerivAt f (-(Di.comp Dc)) (c q) := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) p (c q)).sub hD'
    exact hh.congr_fderiv (zero_sub (Di.comp Dc))
  have hZ := (hMin.isLocalMin univ_mem).hasFDerivAt_eq_zero hF.norm_sq
  intro u
  change inner ℝ (p-S.inclusion q) (mfderiv IF IE S.inclusion q u) = 0
  let L := (mdifferentiable_chart (I := IF) q).mfderiv (mem_chart_source F q)
  have h := congrArg (fun T : F →L[ℝ] ℝ => T (L u)) hZ
  simp only [smul_apply,ContinuousLinearMap.comp_apply,neg_apply,zero_apply,innerSL_apply_apply] at h
  have hInv : Dc (L u) = u := L.symm_apply_apply u
  have heq : f (c q)=p-S.inclusion q := by dsimp [f]; rw [c.left_inv (mem_chart_source F q)]
  have hDi : Di = (show F →L[ℝ] E from mfderiv IF IE S.inclusion q) := by
    dsimp [Di]
    rw [c.left_inv (mem_chart_source F q)]
  rw [heq,hInv,hDi,inner_neg_right] at h
  simp only [two_smul] at h
  change -(inner ℝ (p-S.inclusion q) ((show F →L[ℝ] E from mfderiv IF IE S.inclusion q) u)) +
    -(inner ℝ (p-S.inclusion q) ((show F →L[ℝ] E from mfderiv IF IE S.inclusion q) u)) = 0 at h
  change inner ℝ (p-S.inclusion q) ((show F →L[ℝ] E from mfderiv IF IE S.inclusion q) u) = 0
  linarith only [h]

#print axioms euclideanMetric_apply
#print axioms euclideanAddition_smooth
#print axioms euclideanAddition_vertical
#print axioms normalExp_local_zero
#print axioms minimizer_normal
end CannasHarness.Smooth.Ch06EuclideanNormalGeometry
