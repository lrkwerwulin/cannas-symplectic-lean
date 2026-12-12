import CannasHarness.Chapter06NativeNormalQuadratic
import Mathlib.Geometry.Manifold.PartitionOfUnity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ConvexNormalRefinement
open Ch09NormalChartData Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization
open Ch06PositiveQuadraticControl Ch06NativeNormalQuadratic
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IF"=>𝓘(ℝ,F)

def admissible (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (O:Set (OrthogonalNormalBundle S g)) (p:N):Set ℝ:=
  {r | 0<r ∧ ∀v:orthogonalNormalFiber S g p,
    lengthSq S g (orthogonalNormalPoint p v)<r→ orthogonalNormalPoint p v∈O}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem admissible_convex (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (O:Set (OrthogonalNormalBundle S g)) (p:N):Convex ℝ (admissible S g O p):=by
  intro a ha b hb s t hs ht hst
  refine ⟨convex_Ioi (0:ℝ) ha.1 hb.1 hs ht hst,?_⟩
  intro v hv
  change lengthSq S g (orthogonalNormalPoint p v)<s*a+t*b at hv
  rcases le_total a b with hab|hba
  · apply hb.2 v
    apply lt_of_lt_of_le hv
    calc
      s*a+t*b≤s*b+t*b:=add_le_add (mul_le_mul_of_nonneg_left hab hs) le_rfl
      _=(s+t)*b:=by ring
      _=b:=by rw [hst,one_mul]
  · apply ha.2 v
    apply lt_of_lt_of_le hv
    calc
      s*a+t*b≤s*a+t*a:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hba ht)
      _=(s+t)*a:=by ring
      _=a:=by rw [hst,one_mul]

/-- A real open zero-neighborhood contains a full metric fiber ball
uniformly over an ACTUAL neighborhood of each base point, proved via
true local trivialization and operator-norm coercivity, not assumed. -/
theorem locally_admissible (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (O:Set (OrthogonalNormalBundle S g)) (hO:IsOpen O)
    (hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈O) (p:N):
    ∃r:ℝ,∀ᶠq in 𝓝 p,r∈admissible S g O q:=by
  let d:=data S g p
  let C:=fixedNormal S g p
  let t:=localTriv S g p d
  have htar:(p,(0:C))∈t.target:=⟨d.center,mem_univ _⟩
  have hzero:t.invFun (p,(0:C))=orthogonalNormalPoint (S := S) (g := g) p 0:=by
    change inverse S g p d (p,(0:C))=_
    rw [inverse,dif_pos d.center,map_zero]
  have hpre:t.invFun ⁻¹' O∈𝓝 (p,(0:C)):=
    (t.symm.continuousAt htar) (hO.mem_nhds (by change t.invFun (p,(0:C))∈O;rw [hzero];exact hz p))
  obtain ⟨U,hU,W,hW,hUW⟩:=mem_nhds_prod_iff.mp hpre
  obtain ⟨δ,hδ,hδW⟩:=Metric.mem_nhds_iff.mp hW
  obtain ⟨c,hc,hcoercive⟩:=locally_uniform_coercive (trivialMetric S g p) p
    (trivialMetric_continuousAt S g p) (trivialMetric_positive S g p)
  refine ⟨c*δ*δ,?_⟩
  filter_upwards [hU,d.open_domain.mem_nhds d.center,hcoercive] with q hqU hqd hqc
  refine ⟨mul_pos (mul_pos hc hδ) hδ,?_⟩
  intro v hv
  let w:C:=(fiberEquiv S g p d q hqd).symm v
  have hvalue:trivialMetric S g p q w w=lengthSq S g (orthogonalNormalPoint q v):=by
    rw [trivialMetric_apply S g p q hqd]
    simp only [w,d,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hbound:=hqc w
  rw [hvalue] at hbound
  have hw:‖w‖<δ:=by
    by_contra hn
    have hn':δ≤‖w‖:=le_of_not_gt hn
    have hlow:c*δ*δ≤c*‖w‖*‖w‖:=by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hn' hc.le
      · exact hn'
      · exact hδ.le
      · exact mul_nonneg hc.le (norm_nonneg w)
    exact (not_lt_of_ge (hlow.trans hbound)) hv
  have h: t.invFun (q,w)∈O:=hUW ⟨hqU,hδW (by simpa only [mem_ball_zero_iff] using hw)⟩
  change inverse S g p d (q,w)∈O at h
  rw [inverse,dif_pos hqd] at h
  simpa only [w,ContinuousLinearEquiv.apply_symm_apply] using h

/-- Genuine globally smooth positive squared-radius selection on the
actual nontrivial normal bundle; no trivial bundle, radius, convex
subtube, or zero-neighborhood witness beyond the given O is assumed. -/
theorem exists_convex_normal_refinement [T2Space N] [SigmaCompactSpace N]
    (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (O:Set (OrthogonalNormalBundle S g)) (hO:IsOpen O)
    (hz:∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈O):
    ∃ρ:N→ℝ,ContMDiff IF 𝓘(ℝ,ℝ) ∞ ρ ∧ (∀p:N,0<ρ p) ∧
      ∃V:Set (OrthogonalNormalBundle S g),IsOpen V ∧
        (∀p:N,orthogonalNormalPoint (S := S) (g := g) p 0∈V) ∧ V⊆O ∧
        (∀p:N,Convex ℝ {v:orthogonalNormalFiber S g p | orthogonalNormalPoint p v∈V}):=by
  obtain ⟨ρ,hρ⟩:=exists_contMDiffMap_forall_mem_convex_of_local_const IF
    (admissible_convex S g O) (locally_admissible S g O hO hz)
  let V:Set (OrthogonalNormalBundle S g):={n | lengthSq S g n<ρ n.1.1}
  have hVo:IsOpen V:=isOpen_lt (lengthSq_continuous S g)
    (ρ.contMDiff.continuous.comp (continuous_fst.comp continuous_subtype_val))
  refine ⟨ρ,ρ.contMDiff,(fun p=>(hρ p).1),V,hVo,?_,?_,?_⟩
  · intro p
    change lengthSq S g (orthogonalNormalPoint p 0)<ρ p
    rw [lengthSq_zero]
    exact (hρ p).1
  · intro n hn
    let v:orthogonalNormalFiber S g n.1.1:=⟨(show E from n.1.2.snd),n.2.2⟩
    have he:orthogonalNormalPoint n.1.1 v=n:=normalPoint_eta S g n
    have h:orthogonalNormalPoint n.1.1 v∈O:=(hρ n.1.1).2 v (he.symm ▸ hn)
    exact he ▸ h
  · intro p
    exact lengthSq_fiber_convex S g p (ρ p)

#print axioms admissible_convex
#print axioms locally_admissible
#print axioms exists_convex_normal_refinement
end CannasHarness.Smooth.Ch06ConvexNormalRefinement
