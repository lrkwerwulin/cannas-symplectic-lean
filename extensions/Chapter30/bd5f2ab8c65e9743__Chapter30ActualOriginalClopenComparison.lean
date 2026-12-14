import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.LocallyConstant.Basic

/-! Restrict a native open comparison to the exact clopen agreement locus.
The new source and target are opens of the original manifolds, not just
an abstract equivalent copy, with the original map and inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30OriginalMomentComparison

section Topology
variable {A B C : Type*} [TopologicalSpace A]

/-- Equality of two actual maps is clopen if their difference is locally
constant. No preconnectedness of the carrier is imposed. -/
theorem actual_agreement_isClopen [AddGroup B] (f g : A → B)
    (h : IsLocallyConstant (fun x ↦ f x - g x)) :
    IsClopen {x | f x = g x} := by
  have hL := h.isClopen_fiber 0
  simpa only [sub_eq_zero] using hL

/-- A preconnected piece is retained as soon as it meets the agreement
locus; this works for all components through marked points at once. -/
theorem actual_preconnected_piece_agrees (f g : A → B) {W T : Set A}
    (hW : IsPreconnected W) (hT : IsClopen T) (hEq : T = {x | f x = g x})
    (x : W) (hx : f x = g x) :
    ∀ y ∈ W, f y = g y := by
  have hMem : (x : A) ∈ T := hEq ▸ hx
  have hSub : W ⊆ T := hW.subset_isClopen hT ⟨x, x.property, hMem⟩
  intro y hy
  have hY := hSub hy
  rw [hEq] at hY
  exact hY

variable [TopologicalSpace B]

/-- The true ambient open image of an open set in an already-open
carrier. -/
def actualAmbientOpenImage (U : Opens A) (s : Set U) (hs : IsOpen s) : Opens A :=
  ⟨(Subtype.val : U → A) '' s, U.isOpen.isOpenMap_subtype_val _ hs⟩

theorem actual_ambientOpenImage_mem_iff (U : Opens A) (s : Set U) (hs : IsOpen s) (x : U) :
    x.val ∈ actualAmbientOpenImage U s hs ↔ x ∈ s := by
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (Subtype.ext hxy : y = x) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- Literal inclusion of the true ambient open back into the given
open, keeping the same manifold point. -/
def actualAmbientOpenLift (U : Opens A) (s : Set U) (hs : IsOpen s)
    (x : actualAmbientOpenImage U s hs) : U :=
  ⟨x.val, by
    obtain ⟨y,_,h⟩ := x.property
    exact h ▸ y.property⟩

theorem actual_ambientOpenLift_mem (U : Opens A) (s : Set U) (hs : IsOpen s)
    (x : actualAmbientOpenImage U s hs) :
    actualAmbientOpenLift U s hs x ∈ s :=
  (actual_ambientOpenImage_mem_iff U s hs (actualAmbientOpenLift U s hs x)).mp x.property

end Topology

section Restrict
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

theorem actual_ambientOpenLift_smooth (U : Opens M) (s : Set U) (hs : IsOpen s) :
    ContMDiff IM IM ∞ (actualAmbientOpenLift U s hs) :=
  (ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_subtype_val

/-- The true ambient target of the restriction is the original
comparison's image, open by its own homeomorphism. -/
def actualAmbientComparisonTarget (U : Opens M) (V : Opens N)
    (e : Diffeomorph IM IN U V ∞) (s : Set U) (hs : IsOpen s) : Opens N :=
  actualAmbientOpenImage V ((e : U→V) '' s) (e.toHomeomorph.isOpenMap s hs)

/-- The actual restriction of a genuine diffeomorphism, with its actual
inverse, between genuine opens of the two original manifolds. -/
def actualAmbientRestrictedComparison (U : Opens M) (V : Opens N)
    (e : Diffeomorph IM IN U V ∞) (s : Set U) (hs : IsOpen s) :
    Diffeomorph IM IN (actualAmbientOpenImage U s hs)
      (actualAmbientComparisonTarget (E:=E) (F:=F) U V e s hs) ∞ := by
  let W₀ := actualAmbientOpenImage U s hs
  let W₁ := actualAmbientComparisonTarget (E:=E) (F:=F) U V e s hs
  let hV : IsOpen ((e : U→V) '' s) := e.toHomeomorph.isOpenMap s hs
  let i := actualAmbientOpenLift U s hs
  let j := actualAmbientOpenLift V ((e : U→V) '' s) hV
  let f (x : W₀) : W₁ :=
    ⟨(e (i x)).val, ⟨e (i x), ⟨i x,actual_ambientOpenLift_mem U s hs x,rfl⟩, rfl⟩⟩
  let g (y : W₁) : W₀ :=
    ⟨(e.symm (j y)).val, ⟨e.symm (j y), by
      obtain ⟨u,hu,huY⟩ := actual_ambientOpenLift_mem V ((e : U→V) '' s) hV y
      change e u = j y at huY
      rw [← huY,e.symm_apply_apply]
      exact hu, rfl⟩⟩
  have hi : ContMDiff IM IM ∞ i := actual_ambientOpenLift_smooth (E:=E) U s hs
  have hj : ContMDiff IN IN ∞ j :=
    actual_ambientOpenLift_smooth (E:=F) V ((e : U→V) '' s) hV
  have kU : ContMDiff IM IM ∞ (Subtype.val : U→M) := contMDiff_subtype_val
  have kV : ContMDiff IN IN ∞ (Subtype.val : V→N) := contMDiff_subtype_val
  have hf : ContMDiff IM IN ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff W₁ f).mp
    change ContMDiff IM IN ∞ ((Subtype.val : V→N) ∘ ((e : U→V) ∘ i))
    exact kV.comp (e.contMDiff.comp hi)
  have hg : ContMDiff IN IM ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff W₀ g).mp
    change ContMDiff IN IM ∞ ((Subtype.val : U→M) ∘ ((e.symm : V→U) ∘ j))
    exact kU.comp (e.symm.contMDiff.comp hj)
  refine ⟨⟨f,g,?_,?_⟩,hf,hg⟩
  · intro x
    apply Subtype.ext
    have h : j (f x) = e (i x) := Subtype.ext rfl
    change (e.symm (j (f x))).val = x.val
    rw [h,e.symm_apply_apply]
    rfl
  · intro x
    apply Subtype.ext
    have h : i (g x) = e.symm (j x) := Subtype.ext rfl
    change (e (i (g x))).val = x.val
    rw [h,e.apply_symm_apply]
    rfl

theorem actual_ambientRestrictedComparison_apply_val (U : Opens M) (V : Opens N)
    (e : Diffeomorph IM IN U V ∞) (s : Set U) (hs : IsOpen s)
    (x : actualAmbientOpenImage U s hs) :
    (actualAmbientRestrictedComparison (E:=E) (F:=F) U V e s hs x).val =
      (e (actualAmbientOpenLift U s hs x)).val := rfl

theorem actual_ambientRestrictedComparison_symm_apply_val (U : Opens M) (V : Opens N)
    (e : Diffeomorph IM IN U V ∞) (s : Set U) (hs : IsOpen s)
    (x : actualAmbientComparisonTarget (E:=E) (F:=F) U V e s hs) :
    ((actualAmbientRestrictedComparison (E:=E) (F:=F) U V e s hs).symm x).val =
      (e.symm (actualAmbientOpenLift V ((e : U→V) '' s) (e.toHomeomorph.isOpenMap s hs) x)).val := rfl

end Restrict

#print axioms actual_agreement_isClopen
#print axioms actual_preconnected_piece_agrees
#print axioms actualAmbientRestrictedComparison
#print axioms actual_ambientRestrictedComparison_symm_apply_val
end CannasHarness.Smooth.Ch30OriginalMomentComparison
