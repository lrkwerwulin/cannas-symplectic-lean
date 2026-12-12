import CannasHarness.Chapter06RiemannianFixedEndpointVariation

/-! One genuine two-endpoint inverse simultaneously gives a smooth
logarithm at every nearby base point in a fixed chart. In particular
the vector balls can be chosen with one common positive radius. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}
variable (A : SprayFlowGerm U g x)
variable (e : OpenPartialHomeomorph (E × E) (E × E))
variable (he : (e : (E × E) → E × E) = fun z => (z.1,A.exp z))

omit [FiniteDimensional ℝ E] in
/-- Restriction of the real endpoint inverse to one base point, with
the actual restricted inverse and the whole restricted open domain. -/
def endpointFiber (q : E) : OpenPartialHomeomorph E E := by
  let j : E → E × E := fun v => (q,v)
  let D := j ⁻¹' e.source
  let T := j ⁻¹' e.target
  let f : E → E := Prod.snd ∘ e ∘ j
  let b : E → E := Prod.snd ∘ e.symm ∘ j
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hF (v : E) : e (j v) = j (f v) := by
    change e (q,v) = (q,(e (q,v)).2)
    rw [he]
  have hB (y : E) (hy : y ∈ T) : e.symm (j y) = j (b y) := by
    change e.symm (q,y) = (q,(e.symm (q,y)).2)
    have hh := e.right_inv hy
    rw [he] at hh
    have h1 : (e.symm (q,y)).1 = q := congrArg (fun u : E × E => u.1) hh
    exact Prod.ext h1 rfl
  refine
    { toPartialEquiv :=
        { toFun := f
          invFun := b
          source := D
          target := T
          map_source' := by
            intro v hv
            change j (f v) ∈ e.target
            rw [← hF]
            exact e.map_source hv
          map_target' := by
            intro y hy
            change j (b y) ∈ e.source
            rw [← hB y hy]
            exact e.map_target hy
          left_inv' := ?_
          right_inv' := ?_ }
      open_source := e.open_source.preimage hj
      open_target := e.open_target.preimage hj
      continuousOn_toFun := continuousOn_snd.comp (e.continuousOn.comp hj.continuousOn (fun _ h => h))
        (mapsTo_univ _ _)
      continuousOn_invFun := continuousOn_snd.comp (e.continuousOn_symm.comp hj.continuousOn (fun _ h => h))
        (mapsTo_univ _ _) }
  · intro v hv
    change (e.symm (j (f v))).2 = v
    rw [← hF,e.left_inv hv]
  · intro y hy
    change (e (j (b y))).2 = y
    rw [← hB y hy,e.right_inv hy]

omit [FiniteDimensional ℝ E] in
lemma endpointFiber_apply (q v : E) : endpointFiber A e he q v = A.exp (q,v) := by
  change (e (q,v)).2 = _
  rw [he]

omit [FiniteDimensional ℝ E] in
lemma endpointFiber_symm_apply (q y : E) :
    (endpointFiber A e he q).symm y = (e.symm (q,y)).2 := rfl

/-- Fixed fiber realizations and one radius for all near-diagonal
points in the same ambient chart. The common target also retains its
two-coordinate inverse, including smoothness in the base variable. -/
theorem exists_varying_endpoint_fibers (hz : (x,0) ∈ A.unitDomain) :
    ∃ (e : OpenPartialHomeomorph (E × E) (E × E))
      (he : (e : (E × E) → E × E) = fun z => (z.1,A.exp z))
      (S N : Set (E × E)) (r : ℝ),
      IsOpen S ∧ IsOpen N ∧ 0 < r ∧
      Metric.ball x r ×ˢ Metric.closedBall (0 : E) r ⊆ S ∧
      S ⊆ e.source ∩ A.unitDomain ∧ N = e '' S ∧ N ⊆ e.target ∧
      ContDiffOn ℝ 1 e.symm N ∧
      ∀ q ∈ Metric.ball x r,
        let b := endpointFiber A e he q
        Metric.closedBall (0 : E) r ⊆ b.source ∧
        b '' Metric.closedBall (0 : E) r ⊆ {y | (q,y) ∈ N} ∧
        ContDiffOn ℝ 1 b.symm {y | (q,y) ∈ N} := by
  obtain ⟨e,S,hS,hzS,hSD,he,hReg⟩ := A.endpointPair_regular_near_zero hz
  let N := e '' S
  have hNo : IsOpen N := e.isOpen_image_of_subset_source hS (hSD.trans inter_subset_left)
  have hNt : N ⊆ e.target := by
    rintro _ ⟨v,hv,rfl⟩
    exact e.map_source (hSD hv).1
  have hNe : ContDiffOn ℝ 1 e.symm N := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hReg z hz).contDiffWithinAt
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hzS)
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  have hrl : r < δ := by dsimp [r]; linarith
  have hProd : Metric.ball x r ×ˢ Metric.closedBall (0:E) r ⊆ S := by
    intro z hz
    apply hB
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hz.1).trans hrl,(Metric.mem_closedBall.mp hz.2).trans_lt hrl⟩
  refine ⟨e,he,S,N,r,hS,hNo,hr,hProd,hSD,rfl,hNt,hNe,?_⟩
  intro q hq
  let b := endpointFiber A e he q
  let j : E → E × E := fun y => (q,y)
  refine ⟨fun v hv => (hSD (hProd (show (q,v) ∈ _ from ⟨hq,hv⟩))).1,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    have h := hProd (show (q,v) ∈ _ from ⟨hq,hv⟩)
    have hb : (q,b v) = e (q,v) := by rw [endpointFiber_apply,he]
    exact ⟨(q,v),h,hb.symm⟩
  · have hJ : ContDiff ℝ 1 j := contDiff_const.prodMk contDiff_id
    exact (hNe.comp hJ.contDiffOn (fun _ h => h)).snd

#print axioms endpointFiber_apply
#print axioms exists_varying_endpoint_fibers
end CannasHarness.Smooth.Ch06RiemannianCoordinates
