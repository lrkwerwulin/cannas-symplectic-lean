import CannasHarness.Chapter30ActualNativeAnchoredBandPhaseChart

/-! Compare sections anchored on two (possibly different) physical
levels of the same original band. The overlap is the exact saturated
preimage of the intersection of the two literal quotient opens. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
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
  (a b : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Lb" => (BookPhysicalMomentFibre μ hInv (c+b.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "Qb" => (BookPhysicalMomentQuotient μ hInv (c+b.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "pb" => (bookBandOrbitClass G : Lb → Qb)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "ea" => (bookActualBandLayerHomeo P a)
local notation "eb" => (bookActualBandLayerHomeo P b)
local notation "da" => (bookActualBandLayerOrbitHomeo P a)
local notation "db" => (bookActualBandLayerOrbitHomeo P b)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "rb" => (bookActualAnchoredPhysicalBandReadoutHomeo P b)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local notation "ρb" => (bookActualAnchoredOrbitBandReadoutHomeo P b)

/-- Change the physical anchor, not the underlying reference
point: the old actual comparison identifies both levels. -/
def bookActualPhaseAnchorPhysicalChange : La ≃ₜ Lb :=
  (ea).symm.trans eb

/-- The same change on the actual original orbit quotients. -/
def bookActualPhaseAnchorOrbitChange : Qa ≃ₜ Qb :=
  (da).symm.trans db

local notation "EP" => (bookActualPhaseAnchorPhysicalChange P a b)
local notation "DQ" => (bookActualPhaseAnchorOrbitChange P a b)

theorem book_actual_phase_anchor_reverse (q : Qa) :
    bookActualPhaseAnchorOrbitChange P b a (DQ q) = q := by
  change (da) ((db).symm ((db) ((da).symm q))) = q
  rw [(db).symm_apply_apply,(da).apply_symm_apply]

theorem book_actual_phase_anchor_change_class (z : La) : DQ (pa z) = pb (EP z) := by
  change (db) ((da).symm (pa z)) = pb ((eb) ((ea).symm z))
  have h : (da).symm (pa z) = p₀ ((ea).symm z) := rfl
  rw [h]
  rfl

theorem book_actual_phase_anchor_change_equivariant (g : G) (z : La) :
    EP (g • z) = g • EP z := by
  have h : (ea).symm (g • z) = g • (ea).symm z := by
    apply (ea).injective
    rw [(ea).apply_symm_apply,book_actual_band_layer_homeo_equivariant P a,(ea).apply_symm_apply]
  change (eb) ((ea).symm (g • z)) = g • (eb) ((ea).symm z)
  rw [h,book_actual_band_layer_homeo_equivariant P b]

/-- Changing the anchor of the readout does not change the
actual point written back or the clock at which it is written. -/
theorem book_actual_phase_anchor_write_same (z : La) (t : C) :
    (rb).symm (EP z,t) = (ra).symm (z,t) := by
  change P.physical ((eb).symm ((eb) ((ea).symm z)),t) = P.physical ((ea).symm z,t)
  rw [(eb).symm_apply_apply]

variable [ContinuousConstSMul G M]

theorem book_actual_phase_anchor_readout_orbit (q : Q_U) :
    ρb q = (DQ ((ρa q).1),(ρa q).2) := by
  let H₁ : Q_U ≃ₜ (Q₀×C) := bookActualMomentBandOrbitProduct P
  change ((db) (H₁ q).1,(H₁ q).2) = ((db) ((da).symm ((da) (H₁ q).1)),(H₁ q).2)
  rw [(da).symm_apply_apply]

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+b.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+b.val))]
variable {x : BookPhysicalMomentFibre μ hInv (c+a.val)}
  {y : BookPhysicalMomentFibre μ hInv (c+b.val)}
  (S : BookActualCenteredOrbitSection (E:=F) (H:=H) G x)
  (T : BookActualCenteredOrbitSection (E:=F) (H:=H) G y)

/-- The exact overlap, in the source anchor's actual base.
The reverse open is the same definition with the anchors swapped. -/
def bookActualPhaseAnchorOverlapBase : Opens Qa :=
  S.base ⊓ ⟨DQ ⁻¹' T.base,T.base.isOpen.preimage (DQ).continuous⟩

/-- Exact common open on the single original quotient. -/
def bookActualPhaseAnchorOverlapOrbit : Opens Q_U :=
  bookActualAnchoredPhaseBase P a S ⊓ bookActualAnchoredPhaseBase P b T

local notation "Ua" => (bookActualPhaseAnchorOverlapBase P a b S T)
local notation "Ub" => (bookActualPhaseAnchorOverlapBase P b a T S)
local notation "O" => (bookActualPhaseAnchorOverlapOrbit P a b S T)

omit [ContinuousConstSMul G M] in
theorem book_actual_phase_anchor_overlap_base_le : Ua ≤ S.base := inf_le_left

theorem book_actual_phase_anchor_overlap_orbit_iff (q : Q_U) :
    q∈O ↔ (ρa q).1∈Ua := by
  change (q ∈ bookActualAnchoredPhaseBase P a S ∧ q ∈ bookActualAnchoredPhaseBase P b T) ↔
    ((ρa q).1 ∈ S.base ∧ DQ ((ρa q).1) ∈ T.base)
  rw [book_actual_anchored_phase_base_iff P a S q,book_actual_anchored_phase_base_iff P b T q,
    book_actual_phase_anchor_readout_orbit P a b q]

theorem book_actual_phase_anchor_overlap_orbit_swap :
    bookActualPhaseAnchorOverlapOrbit P b a T S = O := inf_comm _ _

/-- Actual open base change in the two original anchor coordinates. -/
def bookActualPhaseAnchorOverlapBaseMap (q : Ua) : Ub :=
  by
    refine ⟨DQ q.val,q.property.2,?_⟩
    change bookActualPhaseAnchorOrbitChange P b a (DQ q.val) ∈ S.base
    rw [book_actual_phase_anchor_reverse P a b q.val]
    exact q.property.1

omit [ContinuousConstSMul G M] in
theorem book_actual_phase_anchor_base_map_reverse (q : Ua) :
    bookActualPhaseAnchorOverlapBaseMap P b a T S (bookActualPhaseAnchorOverlapBaseMap P a b S T q) = q :=
  Subtype.ext (book_actual_phase_anchor_reverse P a b q.val)

variable (hμ : Continuous μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)

/-- The physical open is exactly the original class preimage of
the common quotient overlap, hence saturated with no loss of points. -/
def bookActualPhaseAnchorOverlapPhysical : Opens U :=
  ⟨(p_U : U → Q_U) ⁻¹' O,(O).isOpen.preimage (book_band_orbit_class_continuous G)⟩

local notation "W" => (bookActualPhaseAnchorOverlapPhysical P a b S T hμ)

theorem book_actual_phase_anchor_overlap_physical_exact :
    W = bookActualAnchoredPhasePhysicalOpen P a S hμ ⊓ bookActualAnchoredPhasePhysicalOpen P b T hμ := by
  ext u
  rfl

theorem book_actual_phase_anchor_overlap_physical_iff (u : U) :
    u∈W ↔ pa ((ra u).1)∈Ua := by
  change p_U u∈O ↔ _
  rw [book_actual_phase_anchor_overlap_orbit_iff P a b S T,
    book_actual_anchored_band_readout_class P a u]

theorem book_actual_phase_anchor_overlap_physical_swap :
    bookActualPhaseAnchorOverlapPhysical P b a T S hμ = W := by
  rw [book_actual_phase_anchor_overlap_physical_exact,book_actual_phase_anchor_overlap_physical_exact P a b,
    inf_comm]

end Cannas.ActualBookNearbyFree
