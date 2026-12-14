import CannasHarness.Chapter28CompactClockSaturatedOverlap
import Mathlib.Topology.Algebra.ConstMulAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
namespace CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28CompactClockSaturatedOverlap

/-- The stock orbit setoid of this very action, with the stock
coinduced quotient topology. -/
abbrev ClockOrbitQuotient (G N : Type*) [AddGroup G] [AddAction G N] :=
  Quotient (AddAction.orbitRel G N)

abbrev clockOrbitProjection (G : Type*) {N : Type*} [AddGroup G] [AddAction G N]
    (x : N) : ClockOrbitQuotient G N :=
  Quotient.mk (AddAction.orbitRel G N) x

variable {G N : Type*} [AddGroup G] [AddAction G N]

theorem clockOrbitProjection_eq_iff (x y : N) :
    clockOrbitProjection G x = clockOrbitProjection G y ↔ ∃ a : G, a +ᵥ y = x :=
  ⟨@Quotient.exact N (AddAction.orbitRel G N) x y,
    @Quotient.sound N (AddAction.orbitRel G N) x y⟩

theorem clockOrbitProjection_vadd (a : G) (x : N) :
    clockOrbitProjection G (a +ᵥ x) = clockOrbitProjection G x :=
  (clockOrbitProjection_eq_iff _ _).mpr ⟨a,rfl⟩

variable [TopologicalSpace N]

theorem clockOrbitProjection_continuous :
    Continuous (clockOrbitProjection G : N → ClockOrbitQuotient G N) := continuous_quotient_mk'

theorem clockOrbitProjection_isOpen [ContinuousConstVAdd G N] :
    IsOpenMap (clockOrbitProjection G : N → ClockOrbitQuotient G N) := by
  have h : IsOpenQuotientMap (Quotient.mk (AddAction.orbitRel G N)) :=
    AddAction.isOpenQuotientMap_quotientMk
  exact h.isOpenMap

section Saturation

variable {K W : Type*} [AddCommGroup K] [TopologicalSpace K] [AddAction K N]
  [PseudoMetricSpace W] [Zero W] {r : N} {σ : W → N} {ε : ℝ}
  (B : CompactClockSaturatedProduct (G:=K) r σ ε)
  (hπ : IsOpenMap (clockOrbitProjection K : N → ClockOrbitQuotient K N))

/-- The actual quotient image of the old original saturated window. -/
abbrev clockOrbitWindow : TopologicalSpace.Opens (ClockOrbitQuotient K N) :=
  ⟨clockOrbitProjection K '' (B.imageOpen : Set N), hπ _ B.open_image⟩

/-- No new orbit crosses this old saturated chart boundary. -/
theorem clockOrbitWindow_preimage :
    (clockOrbitProjection K) ⁻¹' (clockOrbitWindow B hπ : Set (ClockOrbitQuotient K N)) =
      (B.imageOpen : Set N) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨a,ha⟩ := (clockOrbitProjection_eq_iff y x).mp he
    apply (B.saturated a x).mp
    exact ha.symm ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem clockOrbitWindow_mem_iff (x : N) :
    clockOrbitProjection K x ∈ clockOrbitWindow B hπ ↔ x ∈ B.imageOpen :=
  Set.ext_iff.mp (clockOrbitWindow_preimage B hπ) x

/-- The zero-phase point gives the actual lift of a disk coordinate
inside the old saturated window. -/
abbrev clockOrbitDiskLift (w : B.diskOpen) : B.imageOpen :=
  ⟨σ w.1,⟨((0:K),w),zero_vadd K _⟩⟩

/-- This is the orbit of the literal disk section on the old carrier. -/
abbrev clockOrbitDiskPoint (w : B.diskOpen) : clockOrbitWindow B hπ :=
  ⟨clockOrbitProjection K (σ w.1),⟨σ w.1,(clockOrbitDiskLift B w).2,rfl⟩⟩

/-- The actual quotient projection forgets exactly the full phase
in the old local product. -/
theorem clockOrbitProjection_product (a : K) (w : B.diskOpen) :
    clockOrbitProjection K (B.homeomorph (a,w) : N) =
      (clockOrbitDiskPoint B hπ w : ClockOrbitQuotient K N) :=
  (congrArg (clockOrbitProjection K) (B.homeomorph_apply (a,w))).trans
    (clockOrbitProjection_vadd a (σ w.1))

private theorem clockOrbitDiskPoint_bijective :
    Bijective (clockOrbitDiskPoint B hπ) := by
  constructor
  · intro u v huv
    obtain ⟨a,ha⟩ := (clockOrbitProjection_eq_iff (σ u.1) (σ v.1)).mp (congrArg Subtype.val huv)
    have h : B.homeomorph (a,v) = B.homeomorph ((0:K),u) :=
      Subtype.ext ((B.homeomorph_apply (a,v)).trans (ha.trans (clockSaturated_zeroPhase_apply B u).symm))
    exact (congrArg Prod.snd (B.homeomorph.injective h)).symm
  · intro y
    obtain ⟨x,hx,he⟩ := y.2
    let u : B.imageOpen := ⟨x,hx⟩
    let v := B.homeomorph.symm u
    refine ⟨v.2,Subtype.ext ?_⟩
    have hv : clockOrbitProjection K (B.homeomorph v : N) = clockOrbitProjection K x :=
      congrArg (fun k : B.imageOpen => clockOrbitProjection K (k:N)) (B.homeomorph.apply_symm_apply u)
    exact (clockOrbitProjection_product B hπ v.1 v.2).symm.trans (hv.trans he)

private theorem clockOrbitDiskPoint_continuous : Continuous (clockOrbitDiskPoint B hπ) := by
  have h : Continuous (fun w : B.diskOpen => (B.homeomorph ((0:K),w) : N)) :=
    continuous_subtype_val.comp (B.homeomorph.continuous.comp (continuous_const.prodMk continuous_id))
  have hs : Continuous (fun w : B.diskOpen => σ w.1) :=
    h.congr (clockSaturated_zeroPhase_apply B)
  exact ((clockOrbitProjection_continuous (G:=K)).comp hs).subtype_mk
    (fun w => (clockOrbitDiskPoint B hπ w).2)

private theorem clockOrbitDiskPoint_isOpenMap : IsOpenMap (clockOrbitDiskPoint B hπ) := by
  intro V hV
  let C : Set (K × B.diskOpen) := Prod.snd ⁻¹' V
  let A : Set N := Subtype.val '' (B.homeomorph '' C)
  have hC : IsOpen C := hV.preimage continuous_snd
  have hA : IsOpen A := B.open_image.isOpenMap_subtype_val _ (B.homeomorph.isOpenMap _ hC)
  have hQ : IsOpen (clockOrbitProjection K '' A) := hπ _ hA
  have hEq : clockOrbitDiskPoint B hπ '' V =
      (Subtype.val : clockOrbitWindow B hπ → ClockOrbitQuotient K N) ⁻¹' (clockOrbitProjection K '' A) := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(B.homeomorph ((0:K),w) : N),
        ⟨B.homeomorph ((0:K),w),⟨((0:K),w),hw,rfl⟩,rfl⟩,clockOrbitProjection_product B hπ 0 w⟩
    · rintro ⟨x,⟨u,⟨b,hb,rfl⟩,rfl⟩,he⟩
      exact ⟨b.2,hb,Subtype.ext ((clockOrbitProjection_product B hπ b.1 b.2).symm.trans he)⟩
  rw [hEq]
  exact hQ.preimage continuous_subtype_val

/-- The genuine quotient window is homeomorphic to the exact
transverse ball via the orbit of the actual old zero-phase section. -/
def clockOrbitDiskHomeomorph : B.diskOpen ≃ₜ clockOrbitWindow B hπ :=
  (Equiv.ofBijective (clockOrbitDiskPoint B hπ) (clockOrbitDiskPoint_bijective B hπ)).toHomeomorphOfContinuousOpen
    (clockOrbitDiskPoint_continuous B hπ) (clockOrbitDiskPoint_isOpenMap B hπ)

theorem clockOrbitDiskHomeomorph_apply (w : B.diskOpen) :
    clockOrbitDiskHomeomorph B hπ w = clockOrbitDiskPoint B hπ w := rfl

end Saturation

#print axioms clockOrbitProjection_eq_iff
#print axioms clockOrbitProjection_isOpen
#print axioms clockOrbitWindow_preimage
#print axioms clockOrbitProjection_product
#print axioms clockOrbitDiskHomeomorph
end CannasHarness.Chapter28ClockSaturatedOrbitQuotient
