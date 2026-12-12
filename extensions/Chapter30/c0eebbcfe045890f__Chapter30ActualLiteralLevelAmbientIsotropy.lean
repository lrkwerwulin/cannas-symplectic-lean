import CannasHarness.Chapter30ActualPhaseAnchorStabilizer
import CannasHarness.Chapter30ActualLiteralLevelIsotropyPatches

/-! The smaller slice stabilizer is literally the original ambient
stabilizer at the original point, after the same subgroup inclusion.
This is not just a stabilizer in the restricted level subtype. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLiteralAmbientIsotropy
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume Ch30ActualLiteralSliceIsotropy

variable {G D E X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace X]

def ActualOriginalLiteralLevelAmbientIsotropy
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X]
    (q : G×X→O) (c : V) : Prop :=
  ∃ (hO : ∀ (a : G) (x : O),ψ.action a x.val∈O)
    (hF : (μ∘(Subtype.val : O→M))∘q=(μ∘s)∘(Prod.snd : G×X→X)),
    letI := actualOriginalPhaseImageAction ψ O hO
    let ν := μ∘(Subtype.val : O→M)
    let m := μ∘s
    ∃ (hν : ∀ (g : G) z,ν (g•z)=ν z) (hm : ∀ (a : H) x,m (a•x)=m x),
      letI := actualNativeFixedLevelMulAction ν c hν
      letI := actualNativeFixedLevelMulAction m c hm
      let r := actualPhaseMomentLevelProjection q ν m hF c
      ∀ x : ActualNativeFixedLevel m c,
        (r (1,x)).val.val=s x.val ∧
        ψ.stabilizer ((r (1,x)).val.val)=(MulAction.stabilizer H x).map H.subtype

theorem actual_original_literal_level_ambient_isotropy
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X] (q : G×X→O) (c : V)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2))
    (hC : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H)
    (hP : ActualOriginalFiniteImageLevelIsotropyPatches ψ μ O s H q c) :
    ActualOriginalLiteralLevelAmbientIsotropy ψ μ O s H q c := by
  obtain ⟨hO,hF,hν,hm,_,_,_,_⟩ := hP
  letI := actualOriginalPhaseImageAction ψ O hO
  let ν := μ∘(Subtype.val : O→M)
  let m := μ∘s
  let L := ActualNativeFixedLevel m c
  let N := ActualNativeFixedLevel ν c
  letI := actualNativeFixedLevelMulAction ν c hν
  letI := actualNativeFixedLevelMulAction m c hm
  let r : G×L→N := actualPhaseMomentLevelProjection q ν m hF c
  have hEq (g : G) (t : G×X) : q (g*t.1,t.2)=g•q t := by
    apply Subtype.ext
    exact (congrFun hPhase (g*t.1,t.2)).trans
      ((ψ.mul g t.1 (s t.2)).trans (congrArg (ψ.action g) (congrFun hPhase t).symm))
  have hL := actual_restricted_phase_level_projection_G_equivariant q ν m hF hEq c hν
  have hDeck := actual_restricted_phase_level_projection_deck_fibers q ν m hF H c hm hC
  refine ⟨hO,hF,hν,hm,fun x=>⟨?_,?_⟩⟩
  · exact (congrFun hPhase ((1:G),x.val)).trans (ψ.one (s x.val))
  · have hSub : ψ.stabilizer ((r (1,x)).val.val)=MulAction.stabilizer G (r (1,x)) := by
      ext g
      change ψ.action g (r (1,x)).val.val=(r (1,x)).val.val ↔ g•r (1,x)=r (1,x)
      exact ⟨fun h=>Subtype.ext (Subtype.ext h),
        fun h=>congrArg (fun z : N=>z.val.val) h⟩
    exact hSub.trans (actual_phase_anchor_stabilizer_eq_embedded H r hL hDeck x)

#print axioms actual_original_literal_level_ambient_isotropy
end CannasHarness.Smooth.Ch30ActualLiteralAmbientIsotropy
