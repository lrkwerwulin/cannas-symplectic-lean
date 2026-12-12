import CannasHarness.Chapter03NormalMusicalEmbedding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03ConormalNativeHomeomorph
open Ch03MetricMusical Ch03NormalMusicalEmbedding Ch09GeneralNormalAtlas Ch09ActualTubularContraction
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "TM" => TangentBundle IE M
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold

def conormalEquiv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    OrthogonalNormalBundle S g≃↥(conormalBundleSet S):=
  Equiv.ofBijective (toConormal S g) (toConormal_bijective S g)

omit [FiniteDimensional ℝ F] [T2Space M] in
@[simp] theorem conormalEquiv_val (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (n : OrthogonalNormalBundle S g) :
    (conormalEquiv S g n).val=conormalMap S g n:=rfl

/-- This is continuity for the ORIGINAL bundle carrier topologies,
not for any transported replacement topology. -/
theorem conormalEquiv_continuous (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) : Continuous (conormalEquiv S g) := by
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  exact (conormalMap_smooth S g).continuous.subtype_mk _

/-- The inverse normal representative is genuinely continuous in the
literal conormal subspace topology. The true base is recovered by the
proved tubular retraction; the vector by the actual inverse musical map.
The empty case is treated without an impossible total retraction. -/
theorem conormalEquiv_symm_continuous [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    Continuous (conormalEquiv S g).symm := by
  rcases isEmpty_or_nonempty N with hN | hN
  · letI:=hN
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨q,_,_⟩:=z.property
    exact isEmptyElim q
  · letI:=hN
    obtain ⟨U,hU,hiU,r,H,hr,_,hEnd,_,hFix⟩:=exists_original_tubular_retraction S
    have h0 : (0 : ℝ)∈timeInterval:=by norm_num [timeInterval]
    have hrS (q : N) : r (S.inclusion q)=q:=S.closedEmbedding.2.1
      ((hEnd (S.inclusion q) (hiU (mem_range_self q))).1.symm.trans (hFix q 0 h0))
    let e:=conormalEquiv S g
    have hK (z : ↥(conormalBundleSet S)) : conormalMap S g (e.symm z)=z.val:=
      congrArg Subtype.val (e.apply_symm_apply z)
    have hvec (z : ↥(conormalBundleSet S)) :
        (e.symm z).val.2=raise g z.val := by
      have h:=congrArg (raise g) (hK z)
      change raise g (lower g (normalProjection S g (e.symm z)))=raise g z.val at h
      rw [raise_lower] at h
      exact h
    have hbase (z : ↥(conormalBundleSet S)) : (e.symm z).val.1=r z.val.proj := by
      have hb:=congrArg Bundle.TotalSpace.proj (hK z)
      change (e.symm z).val.2.proj=z.val.proj at hb
      rw [(e.symm z).property.1] at hb
      rw [←hb,hrS]
    have hproj : Continuous (fun z : ↥(conormalBundleSet S)=>z.val.proj):=
      Ch09NormalLiftCharts.cotangent_proj_smooth.continuous.comp continuous_subtype_val
    have hmem (z : ↥(conormalBundleSet S)) : z.val.proj∈U := by
      obtain ⟨q,hq,_⟩:=z.property
      rw [hq]
      exact hiU (mem_range_self q)
    have hbr : Continuous (fun z : ↥(conormalBundleSet S)=>r z.val.proj):=
      hr.continuousOn.comp_continuous hproj hmem
    have hvr : Continuous (fun z : ↥(conormalBundleSet S)=>raise g z.val):=
      (raise_smooth g).continuous.comp continuous_subtype_val
    have hval : Continuous (fun z : ↥(conormalBundleSet S)=>(e.symm z).val) := by
      have h:=hbr.prodMk hvr
      apply h.congr
      intro z
      exact (Prod.ext (hbase z) (hvec z)).symm
    exact hval.subtype_mk _

/-- Actual native conormal homeomorphism, preserving both ORIGINAL
subspace topologies. It is proved before transporting any smooth atlas. -/
def conormalHomeomorph [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    OrthogonalNormalBundle S g≃ₜ↥(conormalBundleSet S) where
  toEquiv:=conormalEquiv S g
  continuous_toFun:=conormalEquiv_continuous S g
  continuous_invFun:=conormalEquiv_symm_continuous S g

#print axioms conormalEquiv_continuous
#print axioms conormalEquiv_symm_continuous
#print axioms conormalHomeomorph
end CannasHarness.Smooth.Ch03ConormalNativeHomeomorph
