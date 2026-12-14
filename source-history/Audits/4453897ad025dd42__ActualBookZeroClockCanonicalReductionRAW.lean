import CannasHarness.Chapter30ActualCanonicalReferenceSymplectic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace RankTwoActualZeroReferenceAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)

variable {G E F H M : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M]
variable {μ : M → Y}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv 0)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv 0)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv 0)]
  (P : BookActualMomentBandHomeo μ hInv 0 r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv 0)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv 0)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "z₀" => (bookActualPhysicalZeroClock P)
local notation "Lz" => (BookPhysicalMomentFibre μ hInv ((0:Y)+Subtype.val (bookActualPhysicalZeroClock P)))
local notation "Qz" => (BookPhysicalMomentQuotient μ hInv ((0:Y)+Subtype.val (bookActualPhysicalZeroClock P)))
local notation "IH" => 𝓘(ℝ,H)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local instance bookActualZeroClockRankTwoAuditBandProductChart :
    ChartedSpace (F × Y)
      (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens (Y) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0)
    (Y) (↥(bookActualClockOpens (Y) r))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]
local notation "IV" => 𝓘(ℝ,V)

/-- Literal zero original value in rank two: the same smooth closed
nondegenerate field on the original atlas pairs on every ordered
pair as the actual ambient restriction, not merely a zero-level
identification of the underlying sets. -/
theorem audit_rank_two_original_reference_signed_zero_pair
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (hΩs : BookNativeTwoSmoothInCharts Ω) (hΩd : BookNativeTwoClosedInCharts Ω)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball 0 r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (hΩg : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (hΩ : ∀ (y : Lz) (v : E), (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (y : Lz) (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
    BookNativeTwoSmoothInCharts Ω₀ ∧ BookNativeTwoClosedInCharts Ω₀ ∧
    (∀ (q : Q₀) (v : H), (∀ w : H, Ω₀ q ![v,w] = 0) → v = 0) ∧
    ∀ (x : L₀) (v w : F),
      μ (P.physical (x,z₀)).val = 0 ∧
        Ω₀ (p₀ x) ![mfderiv IF IH p₀ x v,mfderiv IF IH p₀ x w] =
          Ω x.val ![mfderiv IF IE i₀ x v,mfderiv IF IE i₀ x w] := by
  obtain ⟨B₀,hS,hD,hN,_⟩ :=
    book_actual_zero_clock_canonical_reference_symplectic P m Ω hΩs hΩd A₀ K hFree₀
      hμ hB hAct hΩg hΩ hHam
  refine ⟨hS,hD,hN,?_⟩
  intro x v w
  let D : F →L[ℝ] H := mfderiv IF IH p₀ x
  let J : F →L[ℝ] E := mfderiv IF IE i₀ x
  let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
  have hh := congrArg (fun Z : BookNativeTwoForm F L₀ => Z x ![v,w]) B₀.pullbackEq
  change (Ω₀ (p₀ x)).compContinuousLinearMap D ![v,w] = (Ω x.val).compContinuousLinearMap J ![v,w] at hh
  rw [book_actual_two_tensor_comp_pair,book_actual_two_tensor_comp_pair] at hh
  exact ⟨book_actual_physical_zero_clock_original_moment P x,hh⟩

end RankTwoActualZeroReferenceAudit

namespace EmptyMarkActualZeroReferenceAudit
private abbrev Y := BookActualClockCoordinates (Fin 0)

variable {G E F H M : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x) = μ x} {c : Y} {r : ℝ}
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "z₀" => (bookActualPhysicalZeroClock P)
local notation "Lz" => (BookPhysicalMomentFibre μ hInv (c+Subtype.val (bookActualPhysicalZeroClock P)))
local notation "Qz" => (BookPhysicalMomentQuotient μ hInv (c+Subtype.val (bookActualPhysicalZeroClock P)))
local notation "pz" => (bookBandOrbitClass G : Lz → Qz)
local notation "IH" => 𝓘(ℝ,H)

/-- An empty marking still has the original zero-clock comparison:
its native derivative and class at any original point read the
canonical field. No axis or identification with the identity map
is needed even in this calibration. -/
theorem audit_empty_mark_actual_zero_reference_chart_jet
    (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (x : L₀) (v w : H) :
    letI := bookActualTransportedLevelAtlas (F:=F) z₀ P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) z₀ P
    let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) z₀ P
    let D : H →L[ℝ] H := mfderiv IH IH (d : Q₀ → Qz) (p₀ x)
    let y := bookActualBandLayerHomeo P z₀ x
    d (p₀ x) = pz y ∧
      bookActualCanonicalReferenceTwoTensor P Ω A₀ (p₀ x) ![v,w] =
        bookActualTransportedReducedTwoTensor z₀ P Ω A₀ (pz y) ![D v,D w] := by
  letI := bookActualTransportedLevelAtlas (F:=F) z₀ P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) z₀ P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) z₀ P
  let D : H →L[ℝ] H := mfderiv IH IH (d : Q₀ → Qz) (p₀ x)
  let y := bookActualBandLayerHomeo P z₀ x
  let Γ := bookActualTransportedReducedTwoTensor z₀ P Ω A₀
  have h : d (p₀ x) = pz y := book_actual_transported_fixed_orbit_class z₀ P x
  refine ⟨h,?_⟩
  change (Γ (d (p₀ x))).compContinuousLinearMap D ![v,w] = Γ (pz y) ![D v,D w]
  rw [h,book_actual_two_tensor_comp_pair]

end EmptyMarkActualZeroReferenceAudit

#print axioms bookActualCanonicalNativeTransportedTwoTensor
#print axioms book_actual_canonical_native_transport_ambient_pullback
#print axioms bookActualPhysicalZeroClock
#print axioms book_actual_physical_zero_clock_value
#print axioms book_actual_physical_zero_clock_original_moment
#print axioms bookActualCanonicalReferenceTwoTensor
#print axioms book_actual_zero_clock_canonical_reference_reduction
#print axioms book_actual_native_two_pullback_smooth_closed
#print axioms book_actual_native_two_diffeomorph_pullback_nondegenerate
#print axioms book_actual_zero_clock_canonical_reference_symplectic
#print axioms RankTwoActualZeroReferenceAudit.audit_rank_two_original_reference_signed_zero_pair
#print axioms EmptyMarkActualZeroReferenceAudit.audit_empty_mark_actual_zero_reference_chart_jet
end Cannas.ActualBookNearbyFree
