import CannasHarness.Chapter30ActualPhaseFixedLevelUnitSection

/-! The pointwise inclusion of the actual product phase level
is the ambient map of the inverse of the already verified literal
level homeomorphism. It has native C-infinity smoothness, not just
continuity in the inherited topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualProductLevelForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas

def actualPhaseProductLevelInclusion {G X Y : Type*}
    (m : X→Y) (c : Y) (p : G×ActualNativeFixedLevel m c) : G×X :=
  (p.1,p.2.val)

theorem actual_product_level_inclusion_is_literal_level_homeomorph_inverse
    {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (f : G×X→Y) (m : X→Y) (hFact : f=m∘(Prod.snd : G×X→X))
    (c : Y) :
    (Subtype.val : ActualPhaseMomentLevel f c→G×X)∘(actualPhaseMomentLevelHomeomorph f m hFact c).symm =
      actualPhaseProductLevelInclusion (G:=G) m c := rfl

/-- The genuine stock product atlas, read with the definitionally
same normed self model for native differential forms. This is a
local chart choice, not a competing global typeclass instance. -/
@[reducible]
def actualPhaseLevelProductCharts {D K G X Y : Type*}
    [TopologicalSpace D] [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace X]
    [ChartedSpace D G] (m : X→Y) (c : Y)
    [ChartedSpace K (ActualNativeFixedLevel m c)] :
    ChartedSpace (D×K) (G×ActualNativeFixedLevel m c) :=
  prodChartedSpace D G K (ActualNativeFixedLevel m c)

variable {G D B K X E N Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IT" => 𝓘(ℝ,D×K)
local notation "IE" => 𝓘(ℝ,E)

theorem actual_product_level_inclusion_smooth
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    ContMDiff IT IE ∞ (actualPhaseProductLevelInclusion (G:=G) m c) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  rw [modelWithCornersSelf_prod]
  have hs₁ : ContMDiff (ModelWithCorners.prod ID IK) ID ∞ (Prod.fst : G×ActualNativeFixedLevel m c→G) := contMDiff_fst
  have hs₂ : ContMDiff (ModelWithCorners.prod ID IK) IK ∞ (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) :=
    contMDiff_snd
  have h : ContMDiff (ModelWithCorners.prod ID IK) IP ∞ (actualPhaseProductLevelInclusion (G:=G) m c) :=
    hs₁.prodMk (hi.comp hs₂)
  exact (actual_cover_adapted_identity_smooth_both IP q hq).1.comp h

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem actual_product_level_inclusion_jet_in_moment_kernel
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→Y) (m : X→Y) (c : Y) (hFact : f=m∘(Prod.snd : G×X→X))
    [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (hf : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq; ContMDiff IE 𝓘(ℝ,Y) ∞ f)
    (p : G×ActualNativeFixedLevel m c) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    let a := actualPhaseProductLevelInclusion (G:=G) m c
    (mfderiv IE 𝓘(ℝ,Y) f (a p) : E→L[ℝ]Y).comp (mfderiv IT IE a p : (D×K)→L[ℝ]E)=0 := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  let a := actualPhaseProductLevelInclusion (G:=G) m c
  have ha := actual_product_level_inclusion_smooth m c hi q hq
  have he : f∘a=(fun _ : G×ActualNativeFixedLevel m c=>c) :=
    funext fun t=>(congrFun hFact (a t)).trans t.2.property
  have h := mfderiv_comp p (hf.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
  rw [he,mfderiv_const] at h
  exact h.symm

#print axioms actual_product_level_inclusion_is_literal_level_homeomorph_inverse
#print axioms actual_product_level_inclusion_smooth
#print axioms actual_product_level_inclusion_jet_in_moment_kernel
end CannasHarness.Smooth.Ch30ActualProductLevelForm
