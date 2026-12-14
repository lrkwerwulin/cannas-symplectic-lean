import CannasHarness.Chapter28OriginalOrbitConeSynchrony
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28OriginalOneOrbitFromSynchronizedCones
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28OriginalOrbitConeSynchrony

section BranchPropagation
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
variable (f : X → Y)
local notation "S" => ({y : Y | ∀ a b : X, f a = y → f b = y → a = b} : Set Y)

/-- A continuous open local homeomorphism with compact Hausdorff total
space propagates an attained singleton fibre through the entire
preconnected base. The proof does not assume a pre-existing covering
atlas: compactness removes all unseen sheets around a one-point fibre,
and separation plus openness preserves two distinct nearby sheets. -/
theorem actualLocalHomeomorph_injective_of_one_fibre (hf : IsLocalHomeomorph f)
    (hsur : Surjective f) (q : Y) (hq : ∀ a b : X, f a = q → f b = q → a = b) :
    Injective f := by
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨x,hx⟩ := hsur y
    obtain ⟨e,hxe,he⟩ := hf x
    let V : Set Y := (f '' e.sourceᶜ)ᶜ
    have hV : IsOpen V := (e.open_source.isClosed_compl.isCompact.image hf.continuous).isClosed.isOpen_compl
    have hyV : y ∈ V := by
      rintro ⟨a,ha,hfa⟩
      have hEq : a = x := hy a x hfa hx
      exact ha (hEq ▸ hxe)
    refine Filter.mem_of_superset (hV.mem_nhds hyV) ?_
    intro z hz a b ha hb
    have hae : a ∈ e.source := by
      by_contra hn
      exact hz ⟨a,hn,ha⟩
    have hbe : b ∈ e.source := by
      by_contra hn
      exact hz ⟨b,hn,hb⟩
    apply e.injOn hae hbe
    rw [← he]
    exact ha.trans hb.symm
  have hCopen : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    change ¬∀ a b : X, f a = y → f b = y → a = b at hy
    push Not at hy
    obtain ⟨a,b,ha,hb,hab⟩ := hy
    obtain ⟨U,V,hU,hV,haU,hbV,hUV⟩ := t2_separation hab
    let W := (f '' U) ∩ (f '' V)
    have hW : IsOpen W := (hf.isOpenMap _ hU).inter (hf.isOpenMap _ hV)
    have hyW : y ∈ W := ⟨⟨a,haU,ha⟩,⟨b,hbV,hb⟩⟩
    refine Filter.mem_of_superset (hW.mem_nhds hyW) ?_
    rintro z ⟨⟨c,hc,hfc⟩,⟨d,hd,hfd⟩⟩ hz
    have he : c = d := hz c d hfc hfd
    exact (Set.disjoint_left.mp hUV hc) (he ▸ hd)
  have hall : S = univ := (show IsClopen S from ⟨⟨hCopen⟩,hSopen⟩).eq_univ ⟨q,hq⟩
  intro a b h
  have hm : f b ∈ S := by rw [hall]; exact mem_univ _
  exact hm a b h rfl
end BranchPropagation

section OriginalFibres
variable {G M E : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
  [PreconnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x)
local notation "Q" => MulAction.orbitRel.Quotient G M
local notation "f" => originalOrbitMomentReadout μ hInv
local notation "r" => originalMomentToActualRange μ hInv
variable [T2Space (MulAction.orbitRel.Quotient G M)]

/-- The literal original orbit moment is injective under the
proved synchrony criterion and an actual one-orbit anchor level.
No connectedness of its other actual fibres is an input. -/
theorem originalOrbitMomentToActualRange_injective_of_sync_and_oneOrbit
    (hμ : Continuous μ) (c : (x : Q) → OriginalOrbitCenteredConeChart f x)
    (hSync : ∀ x y : Q, f x = f y → (c x).cone = (c y).cone)
    (a : E) (ha : a ∈ range μ)
    (hAnchor : ∀ x y : M, μ x = a → μ y = a → x ∈ MulAction.orbit G y) :
    Injective r := by
  letI : PreconnectedSpace (range μ) := Subtype.preconnectedSpace (isPreconnected_range hμ)
  have hl := (originalMomentToActualRange_isLocalHomeomorph_iff μ hInv hμ c).mpr hSync
  have hs : Surjective r := by
    rintro ⟨v,x,hx⟩
    exact ⟨Quotient.mk'' x,Subtype.ext hx⟩
  apply actualLocalHomeomorph_injective_of_one_fibre r hl hs (⟨a,ha⟩ : range μ)
  intro x y hx hy
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  obtain ⟨q,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    (hAnchor p q (congrArg Subtype.val hx) (congrArg Subtype.val hy)))

theorem originalActualMomentFiber_eq_orbit_of_sync_and_oneOrbit
    (hμ : Continuous μ) (c : (x : Q) → OriginalOrbitCenteredConeChart f x)
    (hSync : ∀ x y : Q, f x = f y → (c x).cone = (c y).cone)
    (a : E) (ha : a ∈ range μ)
    (hAnchor : ∀ x y : M, μ x = a → μ y = a → x ∈ MulAction.orbit G y) (p : M) :
    μ ⁻¹' ({μ p} : Set E) = MulAction.orbit G p := by
  have hInj := originalOrbitMomentToActualRange_injective_of_sync_and_oneOrbit μ hInv hμ c hSync
    a ha hAnchor
  ext x
  constructor
  · intro hx
    have hEq : r (Quotient.mk'' x) = r (Quotient.mk'' p) := Subtype.ext hx
    exact MulAction.orbitRel_apply.mp (Quotient.exact (hInj hEq))
  · rintro ⟨g,rfl⟩
    exact hInv g p

/-- The exact type of attained-fibre preconnectedness needed by the
historical Ch28 comparison, now derived from genuine synchronized
orbit charts and one globally verified anchor. The anchor and the
synchrony are retained hypotheses, not claimed for all toric inputs. -/
theorem originalActualMomentFiber_preconnected_of_sync_and_oneOrbit
    [TopologicalSpace G] [PreconnectedSpace G] (hOrbit : ∀ p : M, Continuous (fun g : G => g • p))
    (hμ : Continuous μ) (c : (x : Q) → OriginalOrbitCenteredConeChart f x)
    (hSync : ∀ x y : Q, f x = f y → (c x).cone = (c y).cone)
    (a : E) (ha : a ∈ range μ)
    (hAnchor : ∀ x y : M, μ x = a → μ y = a → x ∈ MulAction.orbit G y)
    (v : E) (hv : v ∈ range μ) : IsPreconnected (μ ⁻¹' ({v} : Set E)) := by
  obtain ⟨p,rfl⟩ := hv
  rw [originalActualMomentFiber_eq_orbit_of_sync_and_oneOrbit μ hInv hμ c hSync a ha hAnchor p]
  exact isPreconnected_range (hOrbit p)
end OriginalFibres

#print axioms actualLocalHomeomorph_injective_of_one_fibre
#print axioms originalOrbitMomentToActualRange_injective_of_sync_and_oneOrbit
#print axioms originalActualMomentFiber_eq_orbit_of_sync_and_oneOrbit
#print axioms originalActualMomentFiber_preconnected_of_sync_and_oneOrbit
end CannasHarness.Chapter28OriginalOneOrbitFromSynchronizedCones
