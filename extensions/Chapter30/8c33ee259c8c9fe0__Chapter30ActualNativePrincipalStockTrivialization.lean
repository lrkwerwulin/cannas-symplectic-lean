import CannasHarness.Chapter30ActualNativePrincipalTripleCoherence
import Mathlib.Topology.FiberBundle.Trivialization

/-! Put the same physical fixed-section chart into the stock
Bundle.Trivialization interface. Neither topology, native atlas,
nor quotient map is constructed afresh. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {G E H X V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace V G] [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IQ IV)
variable {x y : X}
  (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
  (T : BookActualCenteredOrbitSection (E:=E) (H:=H) G y)
variable (hFree : ∀ (g : G) (a : X), g • a = a → g = 1)
variable (hA : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ (fun a : G×X => a.1 • a.2))
  (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (bookBandOrbitClass G : X → BookBandOrbitQuotient G X))
  (hS : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (S.phase hFree))
  (hT : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (T.phase hFree))

include hA hp hS in
/-- The actual coordinate functions are smooth on the true
partial domains. The original global representatives can carry
arbitrary junk outside those domains. -/
theorem native_principal_stock_coordinates_smooth :
    ContMDiffOn IX IP ∞ (fun a : X => (p a,S.phaseGerm hFree a)) S.saturation ∧
    ContMDiffOn IP IX ∞ (fun a : Q×G => a.2 • S.germ a.1)
      ((S.base : Set Q) ×ˢ (univ : Set G)) := by
  constructor
  · intro a ha
    let b : S.saturation := ⟨a,ha⟩
    have he : (fun z : S.saturation => S.phaseGerm hFree z.val) = S.phase hFree :=
      funext (S.phase_germ_on_open hFree)
    have h : ContMDiffAt IX IV ∞ (fun z : S.saturation => S.phaseGerm hFree z.val) b := by
      rw [he]
      exact hS b
    have hh : ContMDiffAt IX IV ∞ (S.phaseGerm hFree) a := contMDiffAt_subtype_iff.mp h
    exact ((hp a).prodMk hh).contMDiffWithinAt
  · intro a ha
    let b : S.base := ⟨a.1,ha.1⟩
    have he : (fun q : S.base => S.germ q.val) = S.lift := funext S.germ_on_base
    have h : ContMDiffAt IQ IX ∞ (fun q : S.base => S.germ q.val) b := by
      rw [he]
      exact S.smooth b
    have hh : ContMDiffAt IQ IX ∞ S.germ a.1 := contMDiffAt_subtype_iff.mp h
    exact ((hA ((a.2,S.germ a.1))).comp a
      (contMDiffAt_snd.prodMk (hh.comp a contMDiffAt_fst))).contMDiffWithinAt

/-- A real stock trivialization of the same original projection,
locally the inverse of the genuine positive phase chart with
base put first. Its source is precisely the old full saturation. -/
def nativePrincipalStockTrivialization : Bundle.Trivialization G p where
  toOpenPartialHomeomorph := {
    toPartialEquiv := {
      toFun := fun a => (p a,S.phaseGerm hFree a)
      invFun := fun a => a.2 • S.germ a.1
      source := S.saturation
      target := (S.base : Set Q) ×ˢ (univ : Set G)
      map_source' := fun a ha => ⟨ha,Set.mem_univ (S.phaseGerm hFree a)⟩
      map_target' := by
        intro a ha
        let q : S.base := ⟨a.1,ha.1⟩
        change p (a.2 • S.germ q.val) ∈ S.base
        rw [S.germ_on_base q,book_actual_fixed_orbit_class_smul,S.projection]
        exact q.property
      left_inv' := by
        intro a ha
        let z : S.saturation := ⟨a,ha⟩
        change S.phaseGerm hFree z.val • S.germ (S.baseReadout z).val = z.val
        rw [S.phase_germ_on_open hFree z,S.germ_on_base (S.baseReadout z)]
        exact S.phase_spec hFree z
      right_inv' := by
        intro a ha
        let q : S.base := ⟨a.1,ha.1⟩
        let z := S.phaseMap (a.2,q)
        change (p (a.2 • S.germ q.val),S.phaseGerm hFree (a.2 • S.germ q.val)) = a
        rw [S.germ_on_base q]
        change (p z.val,S.phaseGerm hFree z.val) = a
        rw [S.phase_germ_on_open hFree z]
        have hq : S.baseReadout z = q := S.phase_map_base (a.2,q)
        apply Prod.ext
        · exact congrArg Subtype.val hq
        · exact (S.phase_unique hFree z a.2 (by rw [hq]; rfl)).symm }
    open_source := S.saturation.isOpen
    open_target := S.base.isOpen.prod isOpen_univ
    continuousOn_toFun := (S.native_principal_stock_coordinates_smooth hFree hA hp hS).1.continuousOn
    continuousOn_invFun := (S.native_principal_stock_coordinates_smooth hFree hA hp hS).2.continuousOn }
  baseSet := S.base
  open_baseSet := S.base.isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl

theorem native_principal_stock_domains :
    let e := S.nativePrincipalStockTrivialization hFree hA hp hS
    e.source = (S.saturation : Set X) ∧ e.baseSet = (S.base : Set Q) ∧
      e.target = (S.base : Set Q) ×ˢ (univ : Set G) :=
  ⟨rfl,rfl,rfl⟩

theorem native_principal_stock_smooth :
    let e := S.nativePrincipalStockTrivialization hFree hA hp hS
    ContMDiffOn IX IP ∞ e e.source ∧ ContMDiffOn IP IX ∞ e.toOpenPartialHomeomorph.symm e.target :=
  S.native_principal_stock_coordinates_smooth hFree hA hp hS

theorem native_principal_stock_exact (z : S.saturation) (a : G × S.base) :
    let e := S.nativePrincipalStockTrivialization hFree hA hp hS
    e z.val = (p z.val,S.phase hFree z) ∧
      e.toOpenPartialHomeomorph.symm (a.2.val,a.1) = a.1 • S.lift a.2 := by
  exact ⟨congrArg (Prod.mk (p z.val)) (S.phase_germ_on_open hFree z),
    congrArg (a.1 • ·) (S.germ_on_base a.2)⟩

/-- On its true saturated source the stock chart is native
principal for the very same original positive left action. -/
theorem native_principal_stock_left_action (z : S.saturation) (g : G) :
    let e := S.nativePrincipalStockTrivialization hFree hA hp hS
    g • z.val ∈ e.source ∧ e (g • z.val) = (p z.val,g * (e z.val).2) := by
  let e := S.nativePrincipalStockTrivialization hFree hA hp hS
  have hb : p (g • z.val) = p z.val := book_actual_fixed_orbit_class_smul G g z.val
  have hgz : g • z.val ∈ S.saturation := by
    change p (g • z.val) ∈ S.base
    rw [hb]
    exact z.property
  let w : S.saturation := ⟨g • z.val,hgz⟩
  have hP : S.baseReadout w = S.baseReadout z := Subtype.ext hb
  have ht : S.phase hFree w = g*S.phase hFree z := by
    apply (S.phase_unique hFree w _ ?_).symm
    rw [hP,mul_smul,S.phase_spec hFree z]
  have hz : (e z.val).2 = S.phase hFree z :=
    congrArg Prod.snd (S.native_principal_stock_exact hFree hA hp hS z ((1:G),S.baseReadout z)).1
  refine ⟨hgz,?_⟩
  exact (S.native_principal_stock_exact hFree hA hp hS w ((1:G),S.baseReadout z)).1.trans
    (Prod.ext hb (ht.trans (congrArg (g * ·) hz.symm)))

/-- This stock fiber coordinate change is literally the tested
native overlap, including the actual right multiplication. -/
theorem native_principal_stock_coord_change (a : G × S.overlapBase T) :
    let eS := S.nativePrincipalStockTrivialization hFree hA hp hS
    let eT := T.nativePrincipalStockTrivialization hFree hA hp hT
    eS.coordChange eT a.2.val a.1 = a.1 * S.overlapGauge T hFree a.2 := by
  let eS := S.nativePrincipalStockTrivialization hFree hA hp hS
  let eT := T.nativePrincipalStockTrivialization hFree hA hp hT
  let w := Opens.inclusion (T.orbit_preimage_le_saturation inf_le_right)
    (S.restrictedPhaseMap inf_le_left a)
  have heS : eS.toOpenPartialHomeomorph.symm (a.2.val,a.1) = w.val :=
    (S.native_principal_stock_exact hFree hA hp hS (S.phaseMap (a.1,Opens.inclusion inf_le_left a.2))
      (a.1,Opens.inclusion inf_le_left a.2)).2
  change (eT (eS.toOpenPartialHomeomorph.symm (a.2.val,a.1))).2 = _
  rw [heS]
  rw [(T.native_principal_stock_exact hFree hA hp hT w ((1:G),T.baseReadout w)).1]
  exact S.overlap_phase_right_product T hFree a

end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
