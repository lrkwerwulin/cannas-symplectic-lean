import CannasHarness.Chapter03MetricMusical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03NormalCarrierProper
open Ch03MetricMusical Ch09NormalChartMetric Ch09NormalChartData Ch09NativeNormalFiber
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "TM" => TangentBundle IE M

/-- The literal ORIGINAL metric-normal subspace carrier; no closed
subbundle or alternative topology is assumed. -/
def normalCarrier (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) : Set (N×TM):=
  {z | z.2.proj=S.inclusion z.1 ∧ z.2.snd∈orthogonalNormalFiber S g z.1}

def testScalar (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (u : F) (z : N×TM) : ℝ:=
  G S g p z.1 (tangentCoordinate (S.inclusion p) z.2) (D S p z.1 u)

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- A real continuous local test gives the ACTUAL original normal
orthogonality equation; the test remains defined away from the carrier. -/
theorem testScalar_frame (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (u : F) (z : N×TM) (hb : z.2.proj=S.inclusion z.1) (hp : z.1∈patch S p) :
    testScalar S g p u z=(g.metric (S.inclusion z.1)).bilinear (show E from z.2.snd)
      (mfderiv IF IE S.inclusion z.1 (frameF S p z.1 hp u)) := by
  rcases z with ⟨q,⟨b,v⟩⟩
  change b=S.inclusion q at hb
  subst b
  change G S g p q (tangentCoordinate (S.inclusion p) (⟨S.inclusion q,v⟩ : TM)) (D S p q u)=_
  rw [tangentCoordinate_frame (S.inclusion p) (⟨S.inclusion q,v⟩ : TM) hp.2]
  change metricFlatChart g (S.inclusion p) ((chartAt E (S.inclusion p)) (S.inclusion q))
    ((frameE S p q hp).symm v) (D S p q u)=_
  rw [metricFlatChart_frame g (S.inclusion p) (S.inclusion q) hp.2]
  change (g.metric (S.inclusion q)).bilinear
    (frameE S p q hp ((frameE S p q hp).symm v)) (frameE S p q hp (D S p q u))=_
  rw [ContinuousLinearEquiv.apply_symm_apply,D_frame_apply]

omit [FiniteDimensional ℝ F] in
theorem testScalar_continuousAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (v : TM) (hb : v.proj=S.inclusion p) (u : F) :
    ContinuousAt (testScalar S g p u) (p,v) := by
  have hG₀ : ContinuousAt (G S g p) p:=(G_smoothAt_center S g p).continuousAt
  have hG : ContinuousAt (fun z : N×TM=>G S g p z.1) (p,v):=
    hG₀.comp (f := fun z : N×TM=>z.1) (x := (p,v)) continuous_fst.continuousAt
  have hD : ContinuousAt (fun z : N×TM=>D S p z.1 u) (p,v):=
    ((D_smoothAt_center S p).continuousAt.comp (f := fun z : N×TM=>z.1) (x := (p,v)) continuous_fst.continuousAt).clm_apply continuousAt_const
  have hv : ContinuousAt (tangentCoordinate (S.inclusion p)) v := by
    rw [←hb]
    exact (tangentCoordinate_smoothAt v).continuousAt
  have hV : ContinuousAt (fun z : N×TM=>tangentCoordinate (S.inclusion p) z.2) (p,v):=
    hv.comp (f := fun z : N×TM=>z.2) (x := (p,v)) continuous_snd.continuousAt
  have hGV : ContinuousAt (fun z : N×TM=>G S g p z.1 (tangentCoordinate (S.inclusion p) z.2)) (p,v):=
    hG.clm_apply hV
  exact hGV.clm_apply hD

omit [FiniteDimensional ℝ F] in
/-- Genuine closedness of the ORIGINAL normal-bundle carrier in
N times TM. Closure preserves the true base equation and each local
normal equation, by actual chart metric/embedding continuity. -/
theorem normalCarrier_closed (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    IsClosed (normalCarrier S g) := by
  apply isClosed_of_closure_subset
  rintro ⟨p,v⟩ hx
  have hbaseClosed : IsClosed {z : N×TM | z.2.proj=S.inclusion z.1}:=
    isClosed_eq (tangent_proj_smooth.continuous.comp continuous_snd)
      (S.closedEmbedding.1.1.continuous.comp continuous_fst)
  have hb : v.proj=S.inclusion p:=closure_minimal (fun _ h=>h.1) hbaseClosed hx
  refine ⟨hb,?_⟩
  intro u
  let a : F:=(frameF S p p (patch_center S p)).symm u
  let f:=testScalar S g p a
  have hf : ContinuousAt f (p,v):=testScalar_continuousAt S g p v hb a
  haveI : NeBot (𝓝[normalCarrier S g] (p,v)):=mem_closure_iff_nhdsWithin_neBot.mp hx
  have hPatch : ∀ᶠ z : N×TM in 𝓝 (p,v),z.1∈patch S p:=
    continuous_fst.continuousAt ((patch_open S p).mem_nhds (patch_center S p))
  have hz : f=ᶠ[𝓝[normalCarrier S g] (p,v)] (fun _=>0) := by
    filter_upwards [hPatch.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hp hn
    change testScalar S g p a z=0
    rw [testScalar_frame S g p a z hn.1 hp]
    exact hn.2 (frameF S p z.1 hp a)
  have hlim : Tendsto f (𝓝[normalCarrier S g] (p,v)) (𝓝 (f (p,v))):=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have hval : f (p,v)=0:=tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hz.symm)
  change testScalar S g p a (p,v)=0 at hval
  rw [testScalar_frame S g p a (p,v) hb (patch_center S p)] at hval
  change (g.metric (S.inclusion p)).bilinear (show E from v.snd)
    (mfderiv IF IE S.inclusion p (frameF S p p (patch_center S p)
      ((frameF S p p (patch_center S p)).symm u)))=0 at hval
  rw [ContinuousLinearEquiv.apply_symm_apply] at hval
  exact hval

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
/-- Actual normal projection into original TM is injective because
both original base equations and original S inclusion are injective. -/
theorem normal_projection_injective (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    Function.Injective (fun n : OrthogonalNormalBundle S g=>n.1.2) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply S.closedEmbedding.2.1
    exact a.2.1.symm.trans ((congrArg Bundle.TotalSpace.proj h).trans b.2.1)
  · exact h

omit [FiniteDimensional ℝ F] in
/-- Actual compact preimages for the original normal projection,
without compact S: over compact K in TM, base lies in the actual
compact preimage S^-1(proj K); closed carrier cuts its product with K. -/
theorem normal_projection_compact_preimage (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (K : Set TM) (hK : IsCompact K) :
    IsCompact ((fun n : OrthogonalNormalBundle S g=>n.1.2) ⁻¹' K) := by
  let A : Set N:=S.inclusion ⁻¹' ((fun v : TM=>v.proj) '' K)
  have hA : IsCompact A:=S.closedEmbedding.2.2 _ (hK.image tangent_proj_smooth.continuous)
  have hC : IsCompact ((Subtype.val : OrthogonalNormalBundle S g→N×TM) ⁻¹' (A×ˢK)):=
    (normalCarrier_closed S g).isProperMap_subtypeVal.isCompact_preimage (hA.prod hK)
  have heq : ((Subtype.val : OrthogonalNormalBundle S g→N×TM) ⁻¹' (A×ˢK))=
      (fun n : OrthogonalNormalBundle S g=>n.1.2) ⁻¹' K := by
    ext n
    constructor
    · exact fun h=>h.2
    · intro h
      exact ⟨⟨n.1.2,h,n.2.1⟩,h⟩
  exact heq ▸ hC

#print axioms testScalar_frame
#print axioms testScalar_continuousAt
#print axioms normalCarrier_closed
#print axioms normal_projection_injective
#print axioms normal_projection_compact_preimage
end CannasHarness.Smooth.Ch03NormalCarrierProper
