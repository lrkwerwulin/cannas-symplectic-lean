import CannasHarness.Chapter09GeneralNormalChartData
import CannasHarness.Chapter09NormalComplementResolver
import CannasHarness.Chapter09NormalBundleTopology
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralNormalFrames
open Ch09NativeNormalFiber Ch09NormalChartMetric Ch09NormalChartData
open Ch09MetricNormalProjector Ch09GeneralNormalChartData Ch09NormalComplementResolver
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def fixedNormal (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) : Submodule ℝ E :=
  normalKernel (G S g p p) (D S p p)

def fixedSplit (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) :
    (F×fixedNormal S g p)≃L[ℝ]E :=
  Ch09NormalComplementResolver.splitEquiv (G S g p p) (D S p p)
    (G_positive S g p p (patch_center S p)) (D_injective_patch S p p (patch_center S p))

def blockFamily (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p q : N) :
    (F×fixedNormal S g p)→L[ℝ]E := block (fixedNormal S g p) (D S p q)

omit [T2Space M] in
theorem block_smoothAt_patch (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p q : N) (hq : q∈patch S p) :
    ContMDiffAt IF 𝓘(ℝ,(F×fixedNormal S g p)→L[ℝ]E) ∞ (blockFamily S g p) q := by
  have hmap : ContDiff ℝ ∞ (fun B : F→L[ℝ]E=>block (fixedNormal S g p) B) := by
    rw [← contDiffOn_univ]
    apply contDiffOn_clm_apply.mpr
    intro z
    exact (contDiffOn_id.clm_apply contDiffOn_const).add contDiffOn_const
  exact hmap.contMDiff.contMDiffAt.comp q (D_smoothAt_patch S p q hq)

omit [T2Space M] in
theorem block_center_invertible (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) : (blockFamily S g p p).IsInvertible := by
  refine ⟨fixedSplit S g p,?_⟩
  apply ContinuousLinearMap.ext
  intro z
  rfl

/-- Actual good base patch; the invertible-block locus is derived, not supplied. -/
structure Data (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) where
  domain : Set N
  open_domain : IsOpen domain
  center : p∈domain
  domain_patch : domain⊆patch S p
  invertible : ∀ q∈domain,(blockFamily S g p q).IsInvertible

omit [T2Space M] in
theorem nonempty_data (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) :
    Nonempty (Data S g p) := by
  letI : CompleteSpace (F×fixedNormal S g p) := FiniteDimensional.complete ℝ _
  obtain ⟨L,hL⟩ := block_center_invertible S g p
  have hn := L.nhds
  rw [hL] at hn
  have hB : {q : N | (blockFamily S g p q).IsInvertible}∈𝓝 p :=
    (block_smoothAt_patch S g p p (patch_center S p)).continuousAt hn
  obtain ⟨U,hsub,hU,hp⟩ := mem_nhds_iff.mp
    (inter_mem ((patch_open S p).mem_nhds (patch_center S p)) hB)
  exact ⟨⟨U,hU,hp,fun _ h=> (hsub h).1,fun _ h=>(hsub h).2⟩⟩

def data (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) : Data S g p :=
  Classical.choice (nonempty_data S g p)

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem frame_normal_iff (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p q : N) (hq : q∈patch S p) (v : E) :
    frameE S p q hq v∈orthogonalNormalFiber S g q ↔
      ∀ u : F,G S g p q v (D S p q u)=0 := by
  have he (u : F) :
      G S g p q v (D S p q u)=
        (g.metric (S.inclusion q)).bilinear (frameE S p q hq v)
          ((show F→L[ℝ]E from mfderiv IF IE S.inclusion q) (frameF S p q hq u)) := by
    rw [G,metricFlatChart_frame g (S.inclusion p) (S.inclusion q) hq.2]
    change (g.metric (S.inclusion q)).bilinear (frameE S p q hq v)
      (frameE S p q hq (D S p q u))=_
    rw [D_frame_apply S p q hq]
    rfl
  constructor
  · intro hv u
    rw [he]
    exact hv ((frameF S p q hq) u)
  · intro hv u
    have h := hv ((frameF S p q hq).symm u)
    rw [he,ContinuousLinearEquiv.apply_symm_apply] at h
    exact h

def frameEquiv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p q : N) (hq : q∈patch S p) :
    normalKernel (G S g p q) (D S p q)≃L[ℝ]orthogonalNormalFiber S g q :=
  ({ toFun := fun v=>⟨frameE S p q hq v.1,(frame_normal_iff S g p q hq v.1).mpr
        (fun u=>congrArg (fun ξ : StrongDual ℝ F=>ξ u) v.2)⟩
     invFun := fun v=>⟨(frameE S p q hq).symm v.1,by
       ext u
       have hv : frameE S p q hq ((frameE S p q hq).symm v.1)∈orthogonalNormalFiber S g q := by
         rw [ContinuousLinearEquiv.apply_symm_apply]
         exact v.2
       exact (frame_normal_iff S g p q hq _).mp hv u⟩
     left_inv := fun v=>Subtype.ext ((frameE S p q hq).symm_apply_apply v.1)
     right_inv := fun v=>Subtype.ext ((frameE S p q hq).apply_symm_apply v.1)
     map_add' := fun v u=>Subtype.ext ((frameE S p q hq).map_add v.1 u.1)
     map_smul' := fun t v=>Subtype.ext ((frameE S p q hq).map_smul t v.1) } :
    normalKernel (G S g p q) (D S p q)≃ₗ[ℝ]orthogonalNormalFiber S g q).toContinuousLinearEquiv

def fiberEquiv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (q : N) (hq : q∈d.domain) :
    fixedNormal S g p≃L[ℝ]orthogonalNormalFiber S g q :=
  (liftEquiv (fixedNormal S g p) (G S g p q) (D S p q)
    (G_positive S g p q (d.domain_patch hq)) (D_injective_patch S p q (d.domain_patch hq))
    (d.invertible q hq)).trans (frameEquiv S g p q (d.domain_patch hq))

omit [T2Space M] in
theorem fiberEquiv_apply (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (q : N) (hq : q∈d.domain) (v : fixedNormal S g p) :
    (fiberEquiv S g p d q hq v).1=
      frameE S p q (d.domain_patch hq) (lift (fixedNormal S g p) (G S g p q) (D S p q) v) := rfl

omit [T2Space M] in
theorem fiberEquiv_symm_apply (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (q : N) (hq : q∈d.domain) (v : orthogonalNormalFiber S g q) :
    (fiberEquiv S g p d q hq).symm v=
      coefficient (fixedNormal S g p) (D S p q) ((frameE S p q (d.domain_patch hq)).symm v.1) := rfl

theorem lift_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (q : N) (hq : q∈d.domain) :
    ContMDiffAt IF 𝓘(ℝ,fixedNormal S g p→L[ℝ]E) ∞
      (fun z=>lift (fixedNormal S g p) (G S g p z) (D S p z)) q :=
  lift_contMDiffAt (fixedNormal S g p) (G_smoothAt_patch S g p q (d.domain_patch hq))
    (D_smoothAt_patch S p q (d.domain_patch hq)) (G_positive S g p q (d.domain_patch hq))
      (D_injective_patch S p q (d.domain_patch hq))

omit [T2Space M] in
theorem coefficient_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (d : Data S g p) (q : N) (hq : q∈d.domain) :
    ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]fixedNormal S g p) ∞
      (fun z=>coefficient (fixedNormal S g p) (D S p z)) q :=
  coefficient_contMDiffAt (fixedNormal S g p) (D_smoothAt_patch S p q (d.domain_patch hq))
    (d.invertible q hq)

#print axioms block_smoothAt_patch
#print axioms block_center_invertible
#print axioms nonempty_data
#print axioms frame_normal_iff
#print axioms fiberEquiv_apply
#print axioms fiberEquiv_symm_apply
#print axioms lift_smoothAt
#print axioms coefficient_smoothAt
end CannasHarness.Smooth.Ch09GeneralNormalFrames
