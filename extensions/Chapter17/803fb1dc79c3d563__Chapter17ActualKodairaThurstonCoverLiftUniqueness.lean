import CannasHarness.Chapter17ActualKodairaThurstonCover
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval

/-! True lift uniqueness for the original covering, on a preconnected
parameter domain. Local injectivity comes from the checked actual cubes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

/-- If continuous f and g lie over the same base map and agree at one
point of a preconnected domain, they agree everywhere. The coincidence
set is closed in the original Hausdorff total space and open by the
literal small covering cubes. -/
theorem ktCoverLifts_eq_of_agree {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (f g : A → Phase) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ a, ktProjection (f a) = ktProjection (g a))
    (a₀ : A) (he : f a₀ = g a₀) : f = g := by
  let C : Set A := {a | f a = g a}
  have hCclosed : IsClosed C := isClosed_eq hf hg
  have hCopen : IsOpen C := by
    apply isOpen_iff_forall_mem_open.2
    intro a ha
    let U := ktLocalCube (f a)
    let V := f ⁻¹' U ∩ g ⁻¹' U
    have ha' : f a = g a := ha
    have haU : f a ∈ U := ktLocalCube_self (f a)
    have hgaU : g a ∈ U := ha' ▸ haU
    have hU : IsOpen U := ktLocalCube_isOpen (f a)
    exact ⟨V,fun a' ha' => ktProjection_injOn_cube (f a) ha'.1 ha'.2 (hp a'),
      (hU.preimage hf).inter (hU.preimage hg),⟨haU,hgaU⟩⟩
  have hu : C = univ := IsClopen.eq_univ ⟨hCclosed,hCopen⟩ ⟨a₀,he⟩
  exact funext fun a => show a ∈ C by rw [hu]; trivial

theorem ktCoverPathLifts_eq (p : I → ActualKTQuotient) (f g : I → Phase)
    (hf : Continuous f) (hg : Continuous g)
    (hfproj : ∀ t, ktProjection (f t) = p t) (hgproj : ∀ t, ktProjection (g t) = p t)
    (hzero : f 0 = g 0) : f = g :=
  ktCoverLifts_eq_of_agree f g hf hg
    (fun t => (hfproj t).trans (hgproj t).symm) 0 hzero

/-- A genuine evenly covered window for the exact original projection. -/
structure KTActualCoverWindow where
  region : Set ActualKTQuotient
  open_region : IsOpen region
  product : (ktProjection ⁻¹' region : Set Phase) ≃ₜ region × PrintedGamma
  projection_readout : ∀ z, (product z).1.val = ktProjection z

def ktActualCoverWindowAt (q : ActualKTQuotient) : {W : KTActualCoverWindow // q ∈ W.region} := by
  apply Classical.choice
  obtain ⟨U,hq,hU,_,H,hH⟩ := ktProjection_has_actual_evenly_covered_windows q
  exact ⟨⟨⟨U,hU,H,hH⟩,hq⟩⟩

#print axioms ktCoverLifts_eq_of_agree
#print axioms ktCoverPathLifts_eq
#print axioms ktActualCoverWindowAt

end CannasHarness.Ch17ActualKodairaThurston
