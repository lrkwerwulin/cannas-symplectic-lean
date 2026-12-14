import CannasHarness.HW23ActualBorelLiftedTriangleSquare
import CannasHarness.HW23ActualBorelGivenPathLift

/-! HW23(2c), footnote 20: actual common-corner bottom/left lifts for
the collapsed clock of any literal base singular triangle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

noncomputable section
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelTriangleEntry

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelSquareStair
open CannasHarness.Smooth.HW23ActualBorelLiftedTriangleSquare
open CannasHarness.Smooth.HW23ActualBorelGivenPathLift
open CannasHarness.Smooth.HW23ActualTriangleSquareClock
open CannasHarness.Ch17ActualKodairaThurston

/-- Paste genuine interval paths along the actual closed square entry.
Agreement is required only at their common corner, where the two sides meet. -/
theorem actualSquareEntry_paste_paths {Z : Type*} [TopologicalSpace Z]
    (B L : C(I,Z)) (h : B 0 = L 0) :
    ∃ M : C(squareGlobalEntry,Z),
      (∀ z : squareGlobalEntry, z.val.2 = 0 → M z = B z.val.1) ∧
      (∀ z : squareGlobalEntry, z.val.1 = 0 → M z = L z.val.2) := by
  let S : Set (I × I) := Icc 0 1 ×ˢ {0}
  let T : Set (I × I) := {0} ×ˢ Icc 0 1
  let f : C(S,Z) := B.comp ⟨fun z ↦ z.val.1,continuous_fst.comp continuous_subtype_val⟩
  let g : C(T,Z) := L.comp ⟨fun z ↦ z.val.2,continuous_snd.comp continuous_subtype_val⟩
  have hS : IsClosed S := isClosed_Icc.prod isClosed_singleton
  have hT : IsClosed T := isClosed_singleton.prod isClosed_Icc
  have hst (z : ↥(S ∩ T)) : f ⟨z.val,z.property.1⟩ = g ⟨z.val,z.property.2⟩ := by
    change B z.val.1 = L z.val.2
    have h1 : z.val.1 = 0 := mem_singleton_iff.mp z.property.2.1
    have h2 : z.val.2 = 0 := mem_singleton_iff.mp z.property.1.2
    rwa [h1,h2]
  refine ⟨squareClosedPaste hS hT f g hst,?_,?_⟩
  · intro z hz
    have hm : z.val ∈ S := ⟨⟨bot_le,le_top⟩,mem_singleton_iff.mpr hz⟩
    exact squareClosedPaste_left hS hT f g hst z hm
  · intro z hz
    have hm : z.val ∈ T := ⟨mem_singleton_iff.mpr hz,⟨bot_le,le_top⟩⟩
    exact squareClosedPaste_right hS hT f g hst z hm

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E]

omit [TopologicalSpace P] [TopologicalSpace E] in
/-- Each actual orbit has a point upstairs formed with the specified fiber
point; no continuous selection of representatives is needed. -/
theorem actualBorelLiftPoint_nonempty (e₀ : E) (b : OrbitSpace G P) :
    ∃ q : BorelSpace G P E, borelProjection G P E q = b := by
  obtain ⟨p,hp⟩ : ∃ p : P, orbitMk G P p = b := Quot.mk_surjective b
  exact ⟨borelMk G P E (p,e₀),(borelProjection_mk G P E p e₀).trans hp⟩

variable [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

include opens charts covers in
/-- Lift both true boundary clocks through the same prescribed original point
and paste the complete bottom/left entry. No connectivity is assumed for E. -/
theorem actualBorelSquareEntry_from_corner (H : C(I × I,OrbitSpace G P))
    (q : BorelSpace G P E) (hq : borelProjection G P E q = H (0,0)) :
    ∃ M : C(squareGlobalEntry,BorelSpace G P E),
      M ⟨(0,0),Or.inl ⟨⟨by rfl,by exact le_top⟩,mem_singleton _⟩⟩ = q ∧
      ∀ z, borelProjection G P E (M z) = H z.val := by
  let B : C(I,OrbitSpace G P) := H.comp
    ⟨fun t ↦ (t,0),continuous_id.prodMk continuous_const⟩
  let L : C(I,OrbitSpace G P) := H.comp
    ⟨fun t ↦ (0,t),continuous_const.prodMk continuous_id⟩
  obtain ⟨b,hb₀,hb⟩ := actualBorelProjection_lift_given_path G P E opens charts covers B q hq
  obtain ⟨l,hl₀,hl⟩ := actualBorelProjection_lift_given_path G P E opens charts covers L q hq
  obtain ⟨M,hM_b,hM_l⟩ := actualSquareEntry_paste_paths b l (hb₀.trans hl₀.symm)
  refine ⟨M,(hM_b _ rfl).trans hb₀,?_⟩
  intro z
  rcases z.property with hz | hz
  · have hy : z.val.2 = 0 := mem_singleton_iff.mp hz.2
    rw [hM_b z hy,hb]
    change H (z.val.1,0) = H z.val
    exact congrArg H (Prod.ext rfl hy.symm)
  · have hx : z.val.1 = 0 := mem_singleton_iff.mp hz.1
    rw [hM_l z hx,hl]
    change H (0,z.val.2) = H z.val
    exact congrArg H (Prod.ext hx.symm rfl)

include opens charts covers in
/-- The collapsed clock of any original singular triangle has a true lifted
square, with the entire common-corner entry taken from its actual bottom and
left paths. This does not identify the upstairs top with a single point. -/
theorem actualBorelTriangleSquare_from_common_corner
    (e₀ : E) (S : KTSingularSimplex (OrbitSpace G P) 2) :
    ∃ L : C(squareGlobalEntry,BorelSpace G P E),
      Nonempty (ActualBorelLiftedTriangleSquare G P E S L) := by
  let H := S.comp triangleSquareClock
  obtain ⟨q,hq⟩ := actualBorelLiftPoint_nonempty G P E e₀ (H (0,0))
  obtain ⟨L,_,hL⟩ := actualBorelSquareEntry_from_corner G P E opens charts covers H q hq
  exact ⟨L,actualBorelTriangleSquare_lift G P E opens charts covers S L hL⟩

end Actual

#print axioms actualSquareEntry_paste_paths
#print axioms actualBorelLiftPoint_nonempty
#print axioms actualBorelSquareEntry_from_corner
#print axioms actualBorelTriangleSquare_from_common_corner
end CannasHarness.Smooth.HW23ActualBorelTriangleEntry
