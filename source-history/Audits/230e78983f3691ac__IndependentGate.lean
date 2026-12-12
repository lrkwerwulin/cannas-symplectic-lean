import CannasHarness.Chapter03ConormalLagrangianComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Conormal37RawAudit
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "TM" => TangentBundle IE M
local notation "CM" => CotangentBundle E M
open Ch03MetricMusical Ch03NormalCarrierProper Ch03NormalMusicalEmbedding
  Ch03ConormalNativeHomeomorph Ch03ConormalLagrangianComplete

theorem raw_exact_original (S : ClosedSubmanifold F N E M) :
    conormalLagrangianStatement S:=corollary_3_7 S

theorem raw_original_topology (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    ∃ h : OrthogonalNormalBundle S g≃ₜ↥(conormalBundleSet S),
      ∀ n,(h n).val=lower g n.val.2 :=
  ⟨conormalHomeomorph S g,fun _=>rfl⟩

theorem raw_no_supplied_metric_or_atlas (S : ClosedSubmanifold F N E M) :
    ∃ charts : ChartedSpace E ↥(conormalBundleSet S),
      letI:=charts
      IsManifold IE ∞ ↥(conormalBundleSet S) ∧
      IsClosedSmoothEmbedding (F := E) (E := CotangentModel E)
        (Subtype.val : ↥(conormalBundleSet S)→CM) ∧
      2*Module.finrank ℝ E=Module.finrank ℝ (CotangentModel E) ∧
      (Form.pullback (E := E) Subtype.val
        (canonicalCotangentForm (E := E) (M := M)) : Form E ↥(conormalBundleSet S) 2)=0 :=
  corollary_3_7 S

theorem raw_literal_ambient_compact_preimages (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (K : Set CM) (hK : IsCompact K) :
    IsCompact ((Subtype.val : ↥(conormalBundleSet S)→CM) ⁻¹' K) := by
  letI:=conormalAtlas S g
  exact (conormal_inclusion_closed_smooth_embedding S g).2.2 K hK

theorem raw_literal_immersion (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI:=conormalAtlas S g
    ∀ z : ↥(conormalBundleSet S), Function.Injective
      (mfderiv IE IC (Subtype.val : ↥(conormalBundleSet S)→CM) z) := by
  letI:=conormalAtlas S g
  exact (conormal_inclusion_closed_smooth_embedding S g).1.2

theorem raw_literal_exact_zero (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI:=conormalAtlas S g
    (Form.pullback (E := E) Subtype.val
      (canonicalCotangentForm (E := E) (M := M)) : Form E ↥(conormalBundleSet S) 2)=0 := by
  letI:=conormalAtlas S g
  letI:=conormal_manifold S g
  exact Ch03ConormalTautologicalComplete.conormal_pullback_canonical S Subtype.val
    (conormal_inclusion_closed_smooth_embedding S g).1.1 (fun z=>z.property)

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] in
theorem raw_unique_true_normal_representative (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (z : ↥(conormalBundleSet S)) :
    ∃! n : OrthogonalNormalBundle S g,toConormal S g n=z := by
  obtain ⟨n,hn⟩:=(toConormal_bijective S g).2 z
  exact ⟨n,hn,fun m hm=>(toConormal_bijective S g).1 (hm.trans hn.symm)⟩

omit [FiniteDimensional ℝ F] [SigmaCompactSpace M] in
theorem raw_original_normal_carrier_closed (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    IsClosed {z : N×TM | z.2.proj=S.inclusion z.1 ∧
      z.2.snd∈orthogonalNormalFiber S g z.1} := normalCarrier_closed S g

theorem raw_empty_submanifold_supported [IsEmpty N] (S : ClosedSubmanifold F N E M) :
    conormalLagrangianStatement S:=corollary_3_7 S

#print axioms raw_exact_original
#print axioms raw_original_topology
#print axioms raw_no_supplied_metric_or_atlas
#print axioms raw_literal_ambient_compact_preimages
#print axioms raw_literal_immersion
#print axioms raw_literal_exact_zero
#print axioms raw_unique_true_normal_representative
#print axioms raw_original_normal_carrier_closed
#print axioms raw_empty_submanifold_supported
end CannasHarness.Smooth.Conormal37RawAudit
