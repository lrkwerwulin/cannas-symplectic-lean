import CannasHarness.Chapter30ActualCanonicalNativeReducedTransport

/-! Actual reference reduction from the literal zero marked clock.
The signed ambient field identity is an explicit premise. Both the
comparison map and the target tensor are the actual constructed ones;
no identity chart, embedding or quotient map is imposed at zero. -/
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

section Clock
variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (P : BookActualMomentBandHomeo μ hInv c r)

/-- The exact zero of the physical clock of the original band. -/
def bookActualPhysicalZeroClock : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r) :=
  ⟨0,Metric.mem_ball_self P.positive_radius⟩

@[simp]
theorem book_actual_physical_zero_clock_value :
    (bookActualPhysicalZeroClock P).val = (0 : BookActualClockCoordinates ι) := rfl

/-- The image point lies on the literal reference moment value.
This is not an assertion of equality to the original representative. -/
theorem book_actual_physical_zero_clock_original_moment
    (z : BookPhysicalMomentFibre μ hInv c) :
    μ (P.physical (z,bookActualPhysicalZeroClock P)).val = c := by
  rw [P.clock,book_actual_physical_zero_clock_value,add_zero]

end Clock

section CanonicalReference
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
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "z₀" => (bookActualPhysicalZeroClock P)
local notation "Lz" => (BookPhysicalMomentFibre μ hInv (c+Subtype.val (bookActualPhysicalZeroClock P)))
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualCanonicalZeroReductionBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Definition of the reference tensor uses the true transported
zero reading, not a supplied reduced form on the reference atlas. -/
def bookActualCanonicalReferenceTwoTensor (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) : BookNativeTwoForm H Q₀ :=
  bookActualCanonicalNativeTransportedTwoTensor z₀ P Ω A₀

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]
local notation "IV" => 𝓘(ℝ,V)

/-- The canonical candidate is the actual reference reduction.
Its original $p₀^*$ is exactly $i₀^*Ω$; the comparison is from
the full signed physical premise at clock zero and the already
constructed target descent, without assuming an equality of maps
at zero. The result is unique on the original reference atlas. -/
theorem book_actual_zero_clock_canonical_reference_reduction
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (hΩg : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (hΩ : ∀ (y : Lz) (v : E), (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (y : Lz) (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
    BookActualReferenceReducedTensor (F:=F) Ω Ω₀ ∧
      ∀ Γ : BookNativeTwoForm H Q₀, BookActualReferenceReducedTensor (F:=F) Ω Γ → Γ = Ω₀ := by
  letI := bookActualTransportedLevelAtlas (F:=F) z₀ P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) z₀ P
  let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
  have hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P) := K.smoothPhysical
  have hΓ := (book_actual_transported_reduced_two_tensor z₀ P m Ω A₀ hFree₀
    hμ hF hB hAct hΩg hΩ hHam).1
  have hPhys := book_actual_canonical_native_transport_ambient_pullback z₀ P Ω A₀ hF hΓ
  have hSigned := book_actual_physical_fixed_clock_signed_tensor P K z₀
  have hZero : bookNativeTwoPullback (E:=F) (F:=H) p₀ Ω₀ = bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω := by
    have h := hPhys.trans hSigned
    simpa only [Ω₀,bookActualCanonicalReferenceTwoTensor,book_actual_physical_zero_clock_value,
      Pi.zero_apply,zero_smul,Finset.sum_const_zero,sub_zero] using h
  refine ⟨⟨hZero⟩,?_⟩
  intro Γ h
  exact book_actual_fixed_orbit_two_pullback_injective A₀ (h.pullbackEq.trans hZero.symm)

end CanonicalReference
end Cannas.ActualBookNearbyFree
