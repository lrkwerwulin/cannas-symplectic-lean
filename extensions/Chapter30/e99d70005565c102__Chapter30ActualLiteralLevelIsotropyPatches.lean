import CannasHarness.Chapter30ActualIsotropyOpenOrbitPatch
import CannasHarness.Chapter30ActualOriginalOpenMomentImageAction

/-! The topology on the true slice level and the existing genuine
quotient comparison give actual point-isotropy patches on the
original regular-level quotient. Continuity on the slice is
derived from the actual diagonal covering, not newly assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualSliceLevelAtlas
open Ch30ActualFiniteLevelSliceAction Ch30FiniteCoverVolume

section Continuity
variable {G X Z V : Type*} [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z]
  (H : Subgroup G) [MulAction H X]

theorem actual_slice_action_continuous_from_diagonal_cover
    (q : G×X→Z) (hC : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H) :
    ContinuousConstSMul H X := by
  letI d := actualDiagonalSliceAction (S:=X) H
  letI : SMul H (G×X) := d.toSMul
  letI : ContinuousConstSMul H (G×X) := hC.toContinuousConstSMul
  have hUnit : Continuous (fun x : X=>((1:G),x)) := continuous_const.prodMk continuous_id
  refine ⟨fun a =>?_⟩
  exact continuous_snd.comp ((continuous_const_smul a).comp hUnit)

omit [TopologicalSpace G] [TopologicalSpace Z] in
theorem actual_literal_slice_level_action_continuous
    [ContinuousConstSMul H X] (m : X→V) (c : V) (hm : ∀ (a : H) x,m (a•x)=m x) :
    letI d := actualNativeFixedLevelMulAction m c hm
    letI : SMul H (ActualNativeFixedLevel m c) := d.toSMul
    ContinuousConstSMul H (ActualNativeFixedLevel m c) := by
  letI d := actualNativeFixedLevelMulAction m c hm
  letI : SMul H (ActualNativeFixedLevel m c) := d.toSMul
  refine ⟨fun a =>?_⟩
  exact ((continuous_const_smul a).comp continuous_subtype_val).subtype_mk _
end Continuity

section Literal
variable {G X Z V : Type*} [Group G] [MulAction G Z]
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z]

def ActualFinitePhaseLevelIsotropyPatches
    (H : Subgroup G) [MulAction H X]
    (q : G×X→Z) (ν : Z→V) (m : X→V) (hFact : ν∘q=m∘(Prod.snd : G×X→X)) (c : V) : Prop :=
  ∃ (hν : ∀ (g : G) z,ν (g•z)=ν z) (hm : ∀ (h : H) x,m (h•x)=m x),
    letI := actualNativeFixedLevelMulAction ν c hν
    letI := actualNativeFixedLevelMulAction m c hm
    let r := actualPhaseMomentLevelProjection q ν m hFact c
    ∃ e : ActualNativeOrbitQuotient G (ActualNativeFixedLevel ν c) ≃ₜ
          ActualNativeOrbitQuotient H (ActualNativeFixedLevel m c),
      (∀ p : G×ActualNativeFixedLevel m c,
        e (actualNativeOrbitClass (G:=G) (r p))=actualNativeOrbitClass (G:=H) p.2) ∧
      (∀ x : ActualNativeFixedLevel m c,
        e.symm (actualNativeOrbitClass (G:=H) x)=actualNativeOrbitClass (G:=G) (r (1,x))) ∧
      ∀ x : ActualNativeFixedLevel m c,
        ActualFiniteIsotropyOrbitPatch H
          (fun u : ActualNativeFixedLevel m c=>actualNativeOrbitClass (G:=G) (r (1,u))) x

theorem actual_finite_phase_level_isotropy_patches [T2Space X]
    (H : Subgroup G) [Finite H] [MulAction H X]
    (q : G×X→Z) (ν : Z→V) (m : X→V) (hFact : ν∘q=m∘(Prod.snd : G×X→X)) (c : V)
    (hC : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H)
    (hOld : ActualFinitePhaseMomentOrbitQuotientComparison H q ν m hFact c) :
    ActualFinitePhaseLevelIsotropyPatches H q ν m hFact c := by
  obtain ⟨hν,hm,_,_,_,e,hFor,hBack⟩ := hOld
  letI := actualNativeFixedLevelMulAction ν c hν
  letI d := actualNativeFixedLevelMulAction m c hm
  letI : SMul H (ActualNativeFixedLevel m c) := d.toSMul
  letI : ContinuousConstSMul H X := actual_slice_action_continuous_from_diagonal_cover H q hC
  letI : ContinuousConstSMul H (ActualNativeFixedLevel m c) :=
    actual_literal_slice_level_action_continuous H m c hm
  refine ⟨hν,hm,e,hFor,hBack,fun x=>?_⟩
  have h := actual_finite_isotropy_orbit_patch (H:=H) e x
  exact (funext hBack) ▸ h
end Literal

section OriginalData
variable {G D E X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace X]

def ActualOriginalFiniteImageLevelIsotropyPatches
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X]
    (q : G×X→O) (c : V) : Prop :=
  ∃ (hO : ∀ (a : G) (x : O),ψ.action a x.val∈O)
    (hF : (μ∘(Subtype.val : O→M))∘q=(μ∘s)∘(Prod.snd : G×X→X)),
    letI := actualOriginalPhaseImageAction ψ O hO
    ActualFinitePhaseLevelIsotropyPatches H q (μ∘(Subtype.val : O→M)) (μ∘s) hF c

theorem actual_original_finite_image_level_isotropy_patches [T2Space X]
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [Finite H] [MulAction H X]
    (q : G×X→O) (c : V)
    (hC : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H)
    (hOld : ActualOriginalFiniteImageLevelOrbitQuotientData ψ μ O s H q c) :
    ActualOriginalFiniteImageLevelIsotropyPatches ψ μ O s H q c := by
  obtain ⟨hO,hF,h⟩ := hOld
  letI := actualOriginalPhaseImageAction ψ O hO
  exact ⟨hO,hF,actual_finite_phase_level_isotropy_patches H q _ _ hF c hC h⟩
end OriginalData

#print axioms actual_slice_action_continuous_from_diagonal_cover
#print axioms actual_literal_slice_level_action_continuous
#print axioms actual_finite_phase_level_isotropy_patches
#print axioms actual_original_finite_image_level_isotropy_patches
end CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy
