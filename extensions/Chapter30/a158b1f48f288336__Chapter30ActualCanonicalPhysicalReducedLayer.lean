import CannasHarness.Chapter30ActualCanonicalZeroClockReduction

/-! Feed the actual fixed-level geometry into the original signed
comparison interface. Every individual input is constructed in
the exact existing transported atlas, not supplied separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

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
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualCanonicalIndividualBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G]
local notation "IV" => 𝓘(ℝ,V)

/-- Original data on the actual ambient band. In particular the
hypotheses are tests on the actual original moment and tensor;
there is no supplied reduced field, chart, axis, or curvature
on a target quotient. The signed coupling is a separate input. -/
structure BookActualPhysicalBandHamiltonianData
    (m : BookActualClockCoordinates ι ≃L[ℝ] V) (Ω : BookNativeTwoForm E M) : Prop where
  freeReference : ∀ (g : G) (z : L₀), g • z = z → g = 1
  smoothMoment : ContMDiff IE IY ∞ μ
  smoothInverseFirst :
    let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage smoothMoment.continuous⟩
    ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1)
  smoothAction : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2)
  invariant : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω
  nondegenerate : ∀ x : M, μ x ∈ Metric.ball c r →
    ∀ v : E, (∀ w : E, Ω x ![v,w] = 0) → v = 0
  hamiltonian : ∀ x : M, μ x ∈ Metric.ball c r → ∀ (a : Y) (v : E),
    Ω x ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m x a,v] =
      ∑ k, a k * (show Y from mfderiv IE IY μ x v) k

variable [CompleteSpace V] [CompleteSpace H] [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

variable (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "pt" => (bookBandOrbitClass G : Lt → Qt)
local notation "IH" => 𝓘(ℝ,H)

/-- The original band hypothesis specializes to the actual,
literal target level through its genuine inclusion in the band. -/
theorem book_actual_canonical_band_layer_reduction_eq
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    bookNativeTwoPullback (E:=F) (F:=H) pt (bookActualTransportedReducedTwoTensor t P Ω A₀) =
      bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  exact (book_actual_transported_reduced_two_tensor t P m Ω A₀ D.freeReference D.smoothMoment
    hF D.smoothInverseFirst D.smoothAction D.invariant
    (fun y => D.nondegenerate y.val (bookActualBandLayerIncl t y).property)
    (fun y => D.hamiltonian y.val (bookActualBandLayerIncl t y).property)).1

/-- Actual individual data for the original interface: its
target atlas, class map, actual native comparison, and its
reduction equation have all been obtained on the same level. -/
def bookActualCanonicalBandReducedLayer
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)) :
    BookActualIndividualReducedLayer (F:=F) (F':=F) (H':=H) t P Ω := by
  letI A := bookActualTransportedLevelAtlas (F:=F) t P
  letI B := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  exact ⟨A,B,book_actual_transported_fixed_orbit_projection t P A₀,
    ⟨e.contMDiff,e.symm.contMDiff⟩,bookActualTransportedReducedTwoTensor t P Ω A₀,
    ⟨book_actual_transported_level_inclusion_smooth t P hF,
      book_actual_canonical_band_layer_reduction_eq P t m Ω A₀ D hF⟩⟩

/-- The layer packaged for the older axial interface reads the same
reference field by the literal earlier transported diffeomorphism. -/
theorem book_actual_canonical_band_layer_transport_eq
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P)) :
    bookActualIndividualTransportedTensor t P A₀
      (bookActualCanonicalBandReducedLayer P t m Ω A₀ D hF) =
      bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀ := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P
  let At := book_actual_transported_fixed_orbit_projection t P A₀
  let S : BookActualPhysicalLayerSmoothness (F:=F) (F':=F) t P :=
    ⟨e.contMDiff,e.symm.contMDiff⟩
  let C := bookActualPhysicalReducedDiffeomorph t P A₀ At S
  let Γ := bookActualTransportedReducedTwoTensor t P Ω A₀
  change bookNativeTwoPullback (E:=H) (F:=H) C Γ = bookNativeTwoPullback (E:=H) (F:=H) d Γ
  have h := (book_actual_physical_reduced_same_homeomorph t P A₀ At S).trans
    (book_actual_transported_fixed_orbit_same_homeomorph (H:=H) t P).symm
  have hFun := congrArg (fun a : Q₀ ≃ₜ Qt => (a : Q₀ → Qt)) h
  exact congrArg (fun a : Q₀ → Qt => bookNativeTwoPullback (E:=H) (F:=H) a Γ) hFun

end Cannas.ActualBookNearbyFree
