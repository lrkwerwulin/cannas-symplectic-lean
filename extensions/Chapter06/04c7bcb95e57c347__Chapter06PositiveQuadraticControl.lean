import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.Compact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
namespace CannasHarness.Smooth.Ch06PositiveQuadraticControl

/-- Strict sublevels of a genuine positive bilinear quadratic form are
convex, without any preselected inner-product norm on its carrier. -/
theorem quadratic_sublevel_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : PositiveInnerProduct V) (R : ℝ):Convex ℝ {v:V | b.bilinear v v<R}:=by
  intro u hu v hv s t hs ht hst
  have hnon:0≤b.bilinear (u-v) (u-v):=by
    by_cases h:u-v=0
    · rw [h,map_zero]
    · exact (b.positive _ h).le
  have hId:b.bilinear (s•u+t•v) (s•u+t•v)=
      s*b.bilinear u u+t*b.bilinear v v-s*t*b.bilinear (u-v) (u-v):=by
    have ht':t=1-s:=by linarith
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul]
    rw [b.symmetric v u,ht']
    ring
  change b.bilinear (s•u+t•v) (s•u+t•v)<R
  rw [hId]
  apply lt_of_le_of_lt (sub_le_self _ (mul_nonneg (mul_nonneg hs ht) hnon))
  exact convex_Iio R hu hv hs ht hst

/-- Genuine finite-dimensional positive quadratic forms have a uniform
positive lower bound against the ORIGINAL norm, even in dimension0. -/
theorem positive_coercive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B:V→L[ℝ]StrongDual ℝ V)
    (hpos:∀v:V,v≠0→0<B v v):
    ∃c:ℝ,0<c ∧ ∀v:V,c*‖v‖*‖v‖≤B v v:=by
  have hC:Continuous (fun v:V=>B v v):=(B.continuous.clm_apply continuous_id)
  obtain ⟨c,hc,hbound⟩:=(isCompact_sphere (0:V) 1).exists_forall_le' hC.continuousOn
    (fun v hv=>hpos v (by
      have hv':‖v‖=1:=by simpa only [mem_sphere,dist_zero_right] using hv
      intro hz;rw [hz,norm_zero] at hv';norm_num at hv'))
  refine ⟨c,hc,?_⟩
  intro v
  by_cases hv:v=0
  · subst v
    simp
  have hr:0<‖v‖:=norm_pos_iff.mpr hv
  let u:V:=‖v‖⁻¹•v
  have hu:u∈sphere (0:V) 1:=by
    simp only [u,mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos hr,inv_mul_cancel₀ hr.ne']
  have hscale:‖v‖•u=v:=by simp [u,smul_smul,hr.ne']
  have hB:B v v=‖v‖*‖v‖*B u u:=by
    conv_lhs=>rw [←hscale]
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  calc
    c*‖v‖*‖v‖=(‖v‖*‖v‖)*c:=by ring
    _≤(‖v‖*‖v‖)*B u u:=mul_le_mul_of_nonneg_left (hbound u hu) (mul_nonneg hr.le hr.le)
    _=B v v:=hB.symm

/-- Actual operator-norm continuity, not a supplied uniform bound,
gives a locally UNIFORM positive coercivity bound for all vectors. -/
theorem locally_uniform_coercive {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B:X→V→L[ℝ]StrongDual ℝ V) (p:X) (hB:ContinuousAt B p)
    (hpos:∀v:V,v≠0→0<B p v v):
    ∃c:ℝ,0<c ∧ ∀ᶠq in 𝓝 p,∀v:V,c*‖v‖*‖v‖≤B q v v:=by
  obtain ⟨c,hc,hbound⟩:=positive_coercive (B p) hpos
  let C:=V→L[ℝ]StrongDual ℝ V
  let cn:NormedAddCommGroup C:=inferInstance
  letI:NormedAddCommGroup C:=cn
  letI:AddCommGroup C:=cn.toAddCommGroup
  letI:Module ℝ C:=inferInstance
  let T:(C×C)→L[ℝ]C:=(ContinuousLinearMap.fst ℝ C C)-ContinuousLinearMap.snd ℝ C C
  have hTv (a b:C) (u v:V):T (a,b) u v=a u v-b u v:=rfl
  have hzero:T (B p,B p)=0:=by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact sub_self _
  have hn:∀ᶠq in 𝓝 p,‖T (B q,B p)‖<c/2:=by
    have hh:ContinuousAt (fun q=>‖T (B q,B p)‖) p:=
      (T.continuous.continuousAt.comp (hB.prodMk continuousAt_const)).norm
    exact hh (isOpen_Iio.mem_nhds (by simpa only [mem_Iio,hzero,norm_zero] using half_pos hc))
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hn] with q hq
  intro v
  have he:B p v v-B q v v≤‖T (B q,B p)‖*‖v‖*‖v‖:=by
    have hneg:-(T (B q,B p) v v)≤‖T (B q,B p) v v‖:=by
      simpa only [Real.norm_eq_abs] using neg_le_abs (T (B q,B p) v v)
    have hh:=hneg.trans ((T (B q,B p)).le_opNorm₂ v v)
    rwa [hTv,neg_sub] at hh
  have hp:‖T (B q,B p)‖*‖v‖*‖v‖≤(c/2)*‖v‖*‖v‖:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq.le (norm_nonneg v)) (norm_nonneg v)
  have hb:=hbound v
  nlinarith

#print axioms quadratic_sublevel_convex
#print axioms positive_coercive
#print axioms locally_uniform_coercive
end CannasHarness.Smooth.Ch06PositiveQuadraticControl
