import CannasHarness.Chapter06RiemannianUnitGeodesicGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The true time-one endpoint has the genuine zero-velocity first jet
and invertible two-endpoint map by the actual inverse function theorem. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 660000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

private theorem deriv_vertical_line (y w : E) :
    HasDerivAt (fun s : ℝ => (y,s • w)) (0,w) 0 := by
  have hh : HasDerivAt (fun s : ℝ => s • w) w 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const w
  exact (hasDerivAt_const 0 y).prodMk hh

private theorem shortExp_deriv_fiber_small (A : SprayFlowGerm U g x) {y w : E}
    (h0 : (y,(0:E)) ∈ ball (x,0) A.radius) (hw : (y,w) ∈ ball (x,0) A.radius) :
    fderiv ℝ A.shortExp (y,0) (0,w) = A.clock • w := by
  let v : ℝ → E × E := fun s => (y,s • w)
  have hv0 : v 0 = (y,0) := by simp [v]
  have hSource : HasDerivAt v (0,w) 0 := deriv_vertical_line y w
  have hF : DifferentiableAt ℝ A.shortExp (y,0) :=
    (A.shortExp_smooth.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  let P : ℝ → E := fun s => (A.phase (s*A.clock,(y,w))).1
  have hEq : A.shortExp ∘ v =ᶠ[𝓝 (0:ℝ)] P := by
    filter_upwards [ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    have hsmall : |s| ≤ 1 := (by simpa only [mem_ball,Real.dist_eq,sub_zero] using hs : |s| < 1).le
    have he := congrArg Prod.fst (A.rescale hw s hsmall A.clock_mem)
    simpa only [SprayFlowGerm.shortExp,Function.comp_apply,v,P,scalePhase_apply,Prod.fst] using he
  have hl := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hSource hv0.symm
  have hTime : HasDerivAt (fun t : ℝ => (A.phase (t,(y,w))).1) w 0 := by
    have ht : (0 : ℝ) ∈ Ioo (-A.radius) A.radius := ⟨by linarith [A.radius_pos], A.radius_pos⟩
    have hs := A.solve _ hw 0 ht
    rw [A.initial _ hw] at hs
    exact hs.fst
  have hScale : HasDerivAt (fun s : ℝ => s*A.clock) A.clock 0 := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const A.clock
  have hr : HasDerivAt P (A.clock • w) 0 :=
    hTime.scomp_of_eq 0 hScale (by simp)
  exact (hl.congr_of_eventuallyEq hEq.symm).unique hr

theorem SprayFlowGerm.shortExp_deriv_fiber (A : SprayFlowGerm U g x) {y : E}
    (h0 : (y,(0:E)) ∈ ball (x,0) A.radius) (w : E) :
    fderiv ℝ A.shortExp (y,0) (0,w) = A.clock • w := by
  let v : ℝ → E × E := fun s => (y,s • w)
  have hv : ContinuousAt v 0 := (deriv_vertical_line y w).continuousAt
  have hv0 : v 0 = (y,0) := by simp [v]
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp
    (hv.preimage_mem_nhds (by rw [hv0];exact isOpen_ball.mem_nhds h0))
  have hr2 : r/2 ∈ ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
    linarith
  have hsmall : (y,(r/2:ℝ) • w) ∈ ball (x,0) A.radius := hrsub hr2
  have hh := shortExp_deriv_fiber_small A h0 hsmall
  apply smul_right_injective E (half_pos hr).ne'
  change (r/2:ℝ) • fderiv ℝ A.shortExp (y,0) (0,w) = (r/2:ℝ) • (A.clock • w)
  rw [← map_smul,show (r/2:ℝ) • ((0:E),w) = (0,(r/2:ℝ) • w) by simp,hh,
    smul_comm A.clock (r/2:ℝ)]

/-- At each zero vector the vertical derivative of the endpoint is
the identity, with no time-normalization loss. -/
theorem SprayFlowGerm.exp_deriv_fiber (A : SprayFlowGerm U g x) {y : E}
    (hy : (y,0) ∈ A.unitDomain) (w : E) :
    fderiv ℝ A.exp (y,0) (0,w) = w := by
  let scale := scalePhase (E := E) A.clock⁻¹
  have hs : scale (y,0) = (y,0) := by simp [scale,scalePhase_apply]
  have hd : DifferentiableAt ℝ A.shortExp (y,0) :=
    (A.shortExp_smooth.contDiffAt (isOpen_ball.mem_nhds
      (by simpa only [SprayFlowGerm.unitDomain,mem_preimage,scalePhase_apply,smul_zero] using hy))).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ A.shortExp (scale (y,0)) := hs.symm ▸ hd
  have hComp := (hd'.hasFDerivAt.comp (y,0) scale.hasFDerivAt).fderiv
  have hE : A.shortExp ∘ scale = A.exp := by
    funext z
    simp only [SprayFlowGerm.exp,SprayFlowGerm.unitPhase,SprayFlowGerm.shortExp,
      Function.comp_apply,scale,scalePhase_apply,mul_one]
  rw [hE] at hComp
  rw [hComp,hs]
  change fderiv ℝ A.shortExp (y,0) (scale (0,w)) = w
  rw [show scale (0,w) = (0,A.clock⁻¹ • w) by rfl, A.shortExp_deriv_fiber
    (by simpa only [SprayFlowGerm.unitDomain,mem_preimage,scalePhase_apply,smul_zero] using hy),
    smul_smul,mul_inv_cancel₀ A.clock_pos.ne',one_smul]

theorem SprayFlowGerm.exp_deriv_base (A : SprayFlowGerm U g x) {y : E}
    (hy : (y,0) ∈ A.unitDomain) (u : E) :
    fderiv ℝ A.exp (y,0) (u,0) = u := by
  let z := ContinuousLinearMap.inl ℝ E E
  have hE : A.exp ∘ z =ᶠ[𝓝 y] id := by
    filter_upwards [z.continuous.continuousAt.preimage_mem_nhds (A.unitDomain_open.mem_nhds hy)] with v hv
    exact A.exp_zero hv
  have hd : DifferentiableAt ℝ A.exp (y,0) :=
    (A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hy)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp y z.hasFDerivAt).fderiv
  rw [hE.fderiv_eq, fderiv_id] at he
  exact (congrArg (fun L : E →L[ℝ] E => L u) he).symm

theorem SprayFlowGerm.exp_deriv (A : SprayFlowGerm U g x) {y : E}
    (hy : (y,0) ∈ A.unitDomain) (u w : E) :
    fderiv ℝ A.exp (y,0) (u,w) = u+w := by
  have eq : (u,w) = (u,0) + (0,w) := by simp
  rw [eq,map_add,A.exp_deriv_base hy u,A.exp_deriv_fiber hy w]

def endpointShear : (E × E) ≃L[ℝ] E × E :=
  let P := ContinuousLinearMap.fst ℝ E E
  let Q := ContinuousLinearMap.snd ℝ E E
  ContinuousLinearEquiv.equivOfInverse (P.prod (P+Q)) (P.prod (Q-P))
    (fun z => by ext <;> simp [P,Q,sub_eq_add_neg,add_assoc])
    (fun z => by ext <;> simp [P,Q,sub_eq_add_neg])

/-- The actual endpoint-pair map yields a local inverse around the
diagonal. Here no injectivity or inverse of the exponential is supplied. -/
theorem SprayFlowGerm.endpointPair_localInverse [FiniteDimensional ℝ E]
    (A : SprayFlowGerm U g x) {y : E} (hy : (y,0) ∈ A.unitDomain) :
    ∃ e : OpenPartialHomeomorph (E × E) (E × E), (y,0) ∈ e.source ∧
      (y,y) ∈ e.target ∧ (e : (E × E) → E × E) = (fun z => (z.1,A.exp z)) ∧
      ContDiffAt ℝ ∞ e.symm (y,y) := by
  letI : CompleteSpace (E × E) := FiniteDimensional.complete ℝ (E × E)
  let P := ContinuousLinearMap.fst ℝ E E
  let f : E × E → E × E := fun z => (z.1,A.exp z)
  have hA := A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hy)
  have hf : ContDiffAt ℝ ∞ f (y,0) := contDiffAt_fst.prodMk hA
  have heq : (endpointShear (E := E) : (E × E) →L[ℝ] E × E) = P.prod (fderiv ℝ A.exp (y,0)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,w⟩
    change (u,u+w) = (u,fderiv ℝ A.exp (y,0) (u,w))
    rw [A.exp_deriv hy u w]
  have hD : HasFDerivAt f (endpointShear (E := E) : (E × E) →L[ℝ] E × E) (y,0) := by
    rw [heq]
    exact P.hasFDerivAt.prodMk (hA.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hD (by simp)
  have hbase : f (y,0) = (y,y) := by simp [f,A.exp_zero hy]
  refine ⟨e,hf.mem_toOpenPartialHomeomorph_source hD (by simp),?_,rfl,?_⟩
  · rw [← hbase]
    exact hf.image_mem_toOpenPartialHomeomorph_target hD (by simp)
  · rw [← hbase]
    exact hf.to_localInverse hD (by simp)

#print axioms SprayFlowGerm.exp_deriv
#print axioms SprayFlowGerm.endpointPair_localInverse

end CannasHarness.Smooth.Ch06RiemannianCoordinates
