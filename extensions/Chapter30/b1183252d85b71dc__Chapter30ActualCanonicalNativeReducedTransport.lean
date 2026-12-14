import CannasHarness.Chapter30ActualTransportedReducedTwoTensor

/-! The pointwise field on the actual reference chart is read by
pullback along the exact individual quotient diffeomorphism, not
by identifying two charted-space structures by fiat. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "pt" => (bookBandOrbitClass G : Lt → Qt)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualCanonicalNativeReducedBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Pull the constructed individual physical reduced field to
the literal reference quotient along the actual charted map. -/
def bookActualCanonicalNativeTransportedTwoTensor (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) : BookNativeTwoForm H Q₀ := by
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  exact bookNativeTwoPullback (E:=H) (F:=H)
    (bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P)
    (bookActualTransportedReducedTwoTensor t P Ω A₀)

/-- The exact two-level reduction calculus reads this very field
on the physical level. The genuine native diffeomorphism is retained
rather than treated as the identity even if the clock is zero. -/
theorem book_actual_canonical_native_transport_ambient_pullback
    (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hΓ :
      letI := bookActualTransportedLevelAtlas (F:=F) t P
      letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
      bookNativeTwoPullback (E:=F) (F:=H) pt (bookActualTransportedReducedTwoTensor t P Ω A₀) =
        bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω) :
    bookNativeTwoPullback (E:=F) (F:=H) p₀ (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) =
      bookNativeTwoPullback (E:=F) (F:=E) (fun z : L₀ => (P.physical (z,t)).val) Ω := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  let At := book_actual_transported_fixed_orbit_projection t P A₀
  let Γ := bookActualTransportedReducedTwoTensor t P Ω A₀
  have hE : BookActualPhysicalLayerSmoothness (F:=F) (F':=F) t P :=
    ⟨e.contMDiff,e.symm.contMDiff⟩
  have hR : BookActualTargetLevelReductionTensor (F':=F) t Ω Γ :=
    ⟨book_actual_transported_level_inclusion_smooth t P hF,hΓ⟩
  have hd : (bookActualPhysicalReducedDiffeomorph t P A₀ At hE : Q₀ → Qt) = (d : Q₀ → Qt) := by
    have h := (book_actual_physical_reduced_same_homeomorph t P A₀ At hE).trans
      (book_actual_transported_fixed_orbit_same_homeomorph (H:=H) t P).symm
    exact congrArg (fun a : Q₀ ≃ₜ Qt => (a : Q₀ → Qt)) h
  have h := book_actual_physical_reduced_ambient_pullback t P A₀ At hE Ω Γ hR
  rw [hd] at h
  exact h

end Cannas.ActualBookNearbyFree
