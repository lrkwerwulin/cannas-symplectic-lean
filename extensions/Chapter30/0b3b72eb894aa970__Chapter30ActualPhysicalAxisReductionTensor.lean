import CannasHarness.Chapter30ActualMarkedAxisClock
import CannasHarness.Chapter30ActualPhysicalFixedReducedAffine

/-! Package only the true native reduction on a single literal
physical level. This is not an atlas or tensor family on the full
band quotient. The transported tensor uses the verified actual layer
diffeomorphism, not a separately supplied quotient map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

section Literal
variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]

/-- The same native carrier as the actual restricted action at this
physical value; the topological subtype is unchanged. -/
abbrev BookPhysicalMomentFibre (μ : M → BookActualClockCoordinates ι)
    (hInv : ∀ (g : G) x, μ (g • x) = μ x) (c : BookActualClockCoordinates ι) :=
  ↥(bookMomentLevelAction μ hInv c)

/-- Its literal orbit quotient with the intrinsic quotient topology. -/
abbrev BookPhysicalMomentQuotient (μ : M → BookActualClockCoordinates ι)
    (hInv : ∀ (g : G) x, μ (g • x) = μ x) (c : BookActualClockCoordinates ι) :=
  BookBandOrbitQuotient G (BookPhysicalMomentFibre μ hInv c)

end Literal

section FixedPhysicalReduction
variable {ι G E F F' H H' M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)

/-- The individual target's actual native data at the exact original
moment value `c+t`. Neither its reduction nor its smooth maps are
constructed by merely choosing an unrelated charted model. -/
structure BookActualIndividualReducedLayer (Ω : BookNativeTwoForm E M) where
  levelCharts : ChartedSpace F' (BookPhysicalMomentFibre μ hInv (c + t.val))
  quotientCharts : ChartedSpace H' (BookPhysicalMomentQuotient μ hInv (c + t.val))
  projection :
    letI := levelCharts
    letI := quotientCharts
    BookFixedOrbitProjection (E:=F') (F:=H') G (X:=BookPhysicalMomentFibre μ hInv (c + t.val))
  actualLayer :
    letI := levelCharts
    BookActualPhysicalLayerSmoothness (F:=F) (F':=F') t P
  form : BookNativeTwoForm H' (BookPhysicalMomentQuotient μ hInv (c + t.val))
  reduction :
    letI := levelCharts
    letI := quotientCharts
    BookActualTargetLevelReductionTensor (F':=F') t Ω form

variable [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "i₀" => (Subtype.val : L₀ → M)

/-- The individual *reference* reduction condition, with the actual
original orbit projection and original level inclusion. -/
structure BookActualReferenceReducedTensor (Ω : BookNativeTwoForm E M)
    (ω₀ : BookNativeTwoForm H (BookPhysicalMomentQuotient μ hInv c)) : Prop where
  pullbackEq : bookNativeTwoPullback (E:=F) (F:=H) p₀ ω₀ =
    bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω

variable {Ω : BookNativeTwoForm E M}
variable (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv c))
  (B : BookActualIndividualReducedLayer (F:=F) (F':=F') (H':=H') t P Ω)

/-- The actual reduced tensor at `c+t`, pulled to the same reference
quotient via the previously verified smooth original orbit map. -/
def bookActualIndividualTransportedTensor : BookNativeTwoForm H (BookPhysicalMomentQuotient μ hInv c) := by
  letI := B.levelCharts
  letI := B.quotientCharts
  exact bookNativeTwoPullback (E:=H) (F:=H')
    (bookActualPhysicalReducedDiffeomorph t P A₀ B.projection B.actualLayer) B.form

/-- Interface lemma for the genuine transported tensor; the newly
packaged charts are simply the exact individual inputs of the
previously verified signed comparison. -/
theorem book_actual_individual_transported_signed_pullback
    (ω₀ : BookNativeTwoForm H (BookPhysicalMomentQuotient μ hInv c))
    {α : ι → BookPhysicalMomentFibre μ hInv c → F →L[ℝ] ℝ}
    {κ : ι → BookNativeTwoForm F (BookPhysicalMomentFibre μ hInv c)}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (B₀ : BookActualReferenceReducedTensor (F:=F) Ω ω₀) :
    bookNativeTwoPullback (E:=F) (F:=H) p₀ (bookActualIndividualTransportedTensor t P A₀ B) =
      bookNativeTwoPullback (E:=F) (F:=H) p₀ ω₀ - ∑ j, t.val j • κ j := by
  letI := B.levelCharts
  letI := B.quotientCharts
  exact book_actual_physical_reduced_signed_pullback t P A₀ B.projection B.actualLayer Ω ω₀
    B.form B.reduction K B₀.pullbackEq

end FixedPhysicalReduction
end Cannas.ActualBookNearbyFree
