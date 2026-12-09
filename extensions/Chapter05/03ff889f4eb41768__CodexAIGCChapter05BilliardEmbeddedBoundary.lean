import CannasHarness.CodexAIGCChapter05BilliardArcBoundary
import Mathlib.Topology.Instances.AddCircle.Real

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
open Set Filter Topology

namespace CannasHarness.Smooth.Ch05Billiard

section
variable {L : ℝ} {K : Set Plane} {χ : ℝ → Plane} (H : RegularPeriodicBoundary L K χ)

def markedBoundaryPoint (t : ℝ) : frontier K := ⟨χ t,H.boundary t⟩

def periodicMarkedBoundary (a : AddCircle L) : frontier K :=
  markedBoundaryPoint H (annulusRepresentative L a)

theorem periodicMarkedBoundary_on_lift (t : ℝ) :
    periodicMarkedBoundary H (t : AddCircle L) = markedBoundaryPoint H t := by
  apply Subtype.ext
  have he := annulusRepresentative_spec L (t : AddCircle L)
  obtain ⟨n,hn⟩ := coe_addCircle_eq_iff_zsmul.mp he
  change χ (annulusRepresentative L (t : AddCircle L)) = χ t
  rw [hn]
  exact (H.periodic.zsmul n) t

theorem periodicMarkedBoundary_bijective : Function.Bijective (periodicMarkedBoundary H) := by
  constructor
  · intro a b he
    have hab := H.injectiveModulo (annulusRepresentative L a) (annulusRepresentative L b)
      (congrArg Subtype.val he)
    simpa only [annulusRepresentative_spec] using hab
  · intro b
    obtain ⟨t,ht⟩ := H.coversBoundary b.val b.property
    refine ⟨(t : AddCircle L),?_⟩
    rw [periodicMarkedBoundary_on_lift]
    exact Subtype.ext ht

theorem periodicMarkedBoundary_continuous : Continuous (periodicMarkedBoundary H) := by
  have hquot : IsQuotientMap (fun t : ℝ ↦ (t : AddCircle L)) :=
    QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)
  refine hquot.continuous_iff.mpr ?_
  have he : periodicMarkedBoundary H ∘ (fun t : ℝ ↦ (t : AddCircle L)) =
      markedBoundaryPoint H := funext (periodicMarkedBoundary_on_lift H)
  rw [he]
  exact H.smooth.continuous.subtype_mk H.boundary

/-- The periodic boundary marking is an actual homeomorphism from the
compact additive circle onto the actual Hausdorff frontier. -/
def periodicBoundaryHomeomorph : AddCircle L ≃ₜ frontier K := by
  letI : Fact (0 < L) := ⟨H.periodPositive⟩
  let e := Equiv.ofBijective (periodicMarkedBoundary H) (periodicMarkedBoundary_bijective H)
  have he : Continuous e := periodicMarkedBoundary_continuous H
  exact he.homeoOfEquivCompactToT2

theorem periodicBoundaryHomeomorph_on_lift (t : ℝ) :
    periodicBoundaryHomeomorph H (t : AddCircle L) = markedBoundaryPoint H t :=
  periodicMarkedBoundary_on_lift H t

/-- For an open lifted arc, its image is genuinely relatively open in the
actual embedded frontier. In particular, nearby frontier points in an
ambient open neighborhood cannot arise only from distant branches. -/
theorem boundaryLift_image_open (U : Set ℝ) (hU : IsOpen U) :
    IsOpen (markedBoundaryPoint H '' U) := by
  have hOpen : IsOpenMap ((↑) : ℝ → AddCircle L) := QuotientAddGroup.isOpenMap_coe
  have hopen' := (periodicBoundaryHomeomorph H).isOpenMap _ (hOpen U hU)
  rw [Set.image_image] at hopen'
  have he : ((periodicBoundaryHomeomorph H : AddCircle L → frontier K) ∘
      ((↑) : ℝ → AddCircle L)) = markedBoundaryPoint H :=
    funext (periodicBoundaryHomeomorph_on_lift H)
  change IsOpen (((periodicBoundaryHomeomorph H : AddCircle L → frontier K) ∘
    ((↑) : ℝ → AddCircle L)) '' U) at hopen'
  rwa [he] at hopen'

include H in
/-- A genuine ambient open neighborhood selecting a prescribed open
parameter neighborhood among all points of the actual frontier. -/
theorem boundaryLift_exists_ambient_neighborhood (U : Set ℝ) (hU : IsOpen U)
    (t : ℝ) (ht : t ∈ U) :
    ∃ V : Set Plane, IsOpen V ∧ χ t ∈ V ∧
      ∀ p ∈ V, p ∈ frontier K → ∃ u ∈ U, χ u = p := by
  have ho := boundaryLift_image_open H U hU
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp ho
  have he' : markedBoundaryPoint H '' U = Subtype.val ⁻¹' V := he.symm
  have hpt : markedBoundaryPoint H t ∈ markedBoundaryPoint H '' U := ⟨t,ht,rfl⟩
  rw [he'] at hpt
  refine ⟨V,hV,hpt,?_⟩
  intro p hp hpf
  have hp' : (⟨p,hpf⟩ : frontier K) ∈ Subtype.val ⁻¹' V := hp
  rw [← he'] at hp'
  obtain ⟨u,hu,hev⟩ := hp'
  exact ⟨u,hu,congrArg Subtype.val hev⟩

end

end CannasHarness.Smooth.Ch05Billiard
