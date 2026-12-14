import CannasHarness.Chapter09TransportedAtlas
import CannasHarness.Chapter30ActualPhysicalAxisReductionTensor

/-! The literal physical fixed level receives its atlas from the
same reference level along the actual band restriction. Its
pre-existing subtype topology is not replaced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Smooth

variable {ι G F M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "T" => (bookActualBandLayerHomeo P t)
local notation "IF" => 𝓘(ℝ,F)

/-- A specified native atlas on the literal target physical level,
transported via the actual restriction of the original band map. -/
@[implicit_reducible]
def bookActualTransportedLevelAtlas : ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+t.val)) :=
  Ch09TransportedAtlas.chartedSpace (bookActualBandLayerHomeo P t).symm
    (ContinuousLinearEquiv.refl ℝ F)

theorem book_actual_transported_level_manifold [IsManifold IF ∞ L₀] :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    IsManifold IF ∞ Lt := by
  exact Ch09TransportedAtlas.manifold (bookActualBandLayerHomeo P t).symm
    (ContinuousLinearEquiv.refl ℝ F)

/-- With that atlas, the actual restriction itself, not an
unrelated identification of abstract manifolds, is a diffeomorphism. -/
def bookActualTransportedLevelDiffeomorph :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    Diffeomorph IF IF L₀ Lt ∞ := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  exact (Ch09TransportedAtlas.diffeomorph (bookActualBandLayerHomeo P t).symm
    (ContinuousLinearEquiv.refl ℝ F)).symm

theorem book_actual_transported_level_same_homeomorph :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    (bookActualTransportedLevelDiffeomorph (F:=F) t P).toHomeomorph = T :=
  rfl

theorem book_actual_transported_level_forward_value (z : L₀) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    (bookActualTransportedLevelDiffeomorph (F:=F) t P z).val = (P.physical (z,t)).val :=
  rfl

theorem book_actual_transported_level_inverse_value (z : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    (bookActualTransportedLevelDiffeomorph (F:=F) t P).symm z =
      (P.physical.symm (bookActualBandLayerIncl t z)).1 :=
  rfl

section Ambient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "N" => (L₀ × C)
local notation "IE" => 𝓘(ℝ,E)
local instance bookActualTransportedProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- The genuine physical inclusion with the transported atlas is
smooth, by the supplied smoothness of the actual ambient band
map along the true constant clock. This does not merely transport
the chart and call the original inclusion smooth. -/
theorem book_actual_transported_level_inclusion_smooth
    (hForward : ContMDiff 𝓘(ℝ,F×Y) IE ∞ (bookActualPhysicalBandAmbient P)) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ContMDiff IF IE ∞ (Subtype.val : Lt → M) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let d := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let j : L₀ → N := fun z => (z,t)
  let g : L₀ → M := bookActualPhysicalBandAmbient P ∘ j
  have hj : ContMDiff IF 𝓘(ℝ,F×Y) ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hg : ContMDiff IF IE ∞ g := hForward.comp hj
  have hMap : g ∘ (d.symm : Lt → L₀) = (Subtype.val : Lt → M) := by
    funext y
    change (T ((T).symm y)).val = y.val
    rw [(T).apply_symm_apply]
  rw [← hMap]
  exact hg.comp d.symm.contMDiff

/-- In this exact transported native atlas, the inclusion has the
unchanged subtype embedding topology and the smoothness just proved. -/
theorem book_actual_transported_level_smooth_embedding_topology
    (hForward : ContMDiff 𝓘(ℝ,F×Y) IE ∞ (bookActualPhysicalBandAmbient P)) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ContMDiff IF IE ∞ (Subtype.val : Lt → M) ∧ IsEmbedding (Subtype.val : Lt → M) :=
  ⟨book_actual_transported_level_inclusion_smooth t P hForward,IsEmbedding.subtypeVal⟩

end Ambient
end Cannas.ActualBookNearbyFree
