import CannasHarness.Chapter30ActualNativeAnchoredBandReadouts

/-! The true open chart base and saturated physical domain,
identified using the old anchored section and the literal
native joint quotient, not independent replacement spaces. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1520000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (P : BookActualMomentBandHomeo μ hInv c r)
  (a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "e₀" => (bookActualBandLayerHomeo P a)
local notation "d₀" => (bookActualBandLayerOrbitHomeo P a)
local notation "ef" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)

/-- Positively translating an actual anchor representative
commutes with the same interpolation along every actual clock. -/
theorem book_actual_anchored_band_write_equivariant
    (g : G) (z : La) (t : C) :
    (ef).symm (g • z,t) = g • (ef).symm (z,t) := by
  have h : (e₀).symm (g • z) = g • (e₀).symm z := by
    apply (e₀).injective
    rw [(e₀).apply_symm_apply,book_actual_band_layer_homeo_equivariant P a,(e₀).apply_symm_apply]
  change P.physical ((e₀).symm (g • z),t) = g • P.physical ((e₀).symm z,t)
  rw [h]
  exact P.equivariant g ((e₀).symm z) t

variable [ContinuousConstSMul G M]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
variable {z : BookPhysicalMomentFibre μ hInv (c+a.val)}
  (S : BookActualCenteredOrbitSection (E:=F) (H:=H) G z)
local notation "eq" => (bookActualAnchoredOrbitBandReadoutHomeo P a)

/-- This is the exact old anchor section's base pulled back to
the original reference quotient, with its real native topology. -/
def bookActualAnchoredPhaseReferenceBase : Opens Q₀ :=
  ⟨(d₀) ⁻¹' S.base,S.base.isOpen.preimage (d₀).continuous⟩

/-- The base open is the exact earlier #655 joint section open,
for this particular anchored reference base. -/
def bookActualAnchoredPhaseBase : Opens Q_U :=
  bookActualNativeBandSectionBase P (bookActualAnchoredPhaseReferenceBase P a S)

theorem book_actual_anchored_phase_base_iff (q : Q_U) :
    q ∈ bookActualAnchoredPhaseBase P a S ↔ ((eq) q).1 ∈ S.base :=
  Iff.rfl

variable (hμ : Continuous μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "V_U" => (bookActualAnchoredPhaseBase P a S)

/-- Not just an arbitrary product domain: the actual saturation
is the original physical projection preimage of that same open. -/
def bookActualAnchoredPhasePhysicalOpen : Opens U :=
  ⟨(p_U : U → Q_U) ⁻¹' V_U,(V_U).isOpen.preimage (book_band_orbit_class_continuous G)⟩

local notation "W_U" => (bookActualAnchoredPhasePhysicalOpen P a S hμ)

/-- True equivalence of membership in the physical saturation
and the fixed-section saturation after the actual anchor readout. -/
theorem book_actual_anchored_phase_physical_open_iff (u : U) :
    u ∈ W_U ↔ ((ef) u).1 ∈ S.saturation := by
  change p_U u ∈ V_U ↔ ((ef) u).1 ∈ S.saturation
  rw [book_actual_anchored_phase_base_iff P a S,
    book_actual_anchored_band_readout_class P a u]
  rfl

/-- Actual fixed-level point at the original anchor underlying
a point of the joint saturated neighborhood. -/
def bookActualAnchoredPhaseFixedPoint (u : W_U) : S.saturation :=
  ⟨((ef) u.val).1,(book_actual_anchored_phase_physical_open_iff P a S hμ _).mp u.property⟩

/-- The original orbit class restricted to the exact same open,
not a projected coordinate with a different base. -/
def bookActualAnchoredPhaseProjection (u : W_U) : V_U :=
  ⟨p_U u.val,u.property⟩

/-- The particular reference section used by #655 for this S:
pull back S by the actual individual physical/base maps. -/
def bookActualAnchoredPhaseReferenceSection (q : bookActualAnchoredPhaseReferenceBase P a S) : L₀ :=
  (e₀).symm (S.lift ⟨(d₀) q.val,q.property⟩)

end Cannas.ActualBookNearbyFree
