import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-! A small homeomorphism invariant for the literal topological part of
Cannas da Silva 18.12(a). Outside a single compact subset, can one assign
three continuous colours, each realized beyond every larger compact set?
This detects three different ways to escape compact subsets, without
requiring a construction of the space of ends. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
open Set Filter Function Metric Topology
open scoped Topology

namespace CannasHarness.Smooth.Ch18EndObstruction

local instance : TopologicalSpace (Fin 3) := ⊥
local instance : DiscreteTopology (Fin 3) := ⟨rfl⟩

/-- Beyond a compact barrier there are at least three continuously
distinguishable ways to escape all compact subsets of the original
ambient space, not merely all compact subsets of the complement. -/
def ThreeEscapingColours (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∃ c : (Kᶜ : Set X) → Fin 3, Continuous c ∧
    ∀ L : Set X, IsCompact L → ∀ i : Fin 3, ∃ x : (Kᶜ : Set X), x.val ∉ L ∧ c x = i

theorem threeEscapingColours_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : ThreeEscapingColours X) : ThreeEscapingColours Y := by
  obtain ⟨K,hK,c,hc,hEscaping⟩ := h
  let K' := e '' K
  have hj (x : (K'ᶜ : Set Y)) : e.symm x.val ∈ (Kᶜ : Set X) := by
    intro H
    exact x.property ⟨e.symm x.val,H,e.apply_symm_apply x.val⟩
  let j : (K'ᶜ : Set Y) → (Kᶜ : Set X) := fun x => ⟨e.symm x.val,hj x⟩
  have hjc : Continuous j := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hj
  refine ⟨K',hK.image e.continuous,c ∘ j,hc.comp hjc,?_⟩
  intro L hL i
  obtain ⟨x,hx,hi⟩ := hEscaping (e.symm '' L) (hL.image e.symm.continuous) i
  have he : e x.val ∈ (K'ᶜ : Set Y) := by
    rintro ⟨z,hz,he⟩
    exact x.property (e.injective he ▸ hz)
  refine ⟨⟨e x.val,he⟩,?_,?_⟩
  · intro h
    exact hx ⟨e x.val,h,e.symm_apply_apply x.val⟩
  · have hsame : j ⟨e x.val,he⟩ = x := Subtype.ext (e.symm_apply_apply x.val)
    exact (congrArg c hsame).trans hi

theorem not_threeEscapingColours_compact (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    ¬ ThreeEscapingColours X := by
  rintro ⟨_,_,_,_,h⟩
  obtain ⟨x,hx,_⟩ := h univ isCompact_univ 0
  exact hx (mem_univ x.val)

private theorem colour_eq_on_preconnected {X : Type*} [TopologicalSpace X] {K A : Set X}
    (hA : IsPreconnected A) (hAK : A ⊆ Kᶜ)
    (c : (Kᶜ : Set X) → Fin 3) (hc : Continuous c) (x y : (Kᶜ : Set X))
    (hx : x.val ∈ A) (hy : y.val ∈ A) : c x = c y := by
  let j : A → (Kᶜ : Set X) := fun a => ⟨a.val,hAK a.property⟩
  have hJ : Continuous j := continuous_subtype_val.subtype_mk _
  have hP : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  exact hP.constant (hc.comp hJ) (x := ⟨x.val,hx⟩) (y := ⟨y.val,hy⟩)

/-- A compact exhaustion with at most two preconnected tails outside
a sufficiently large compact set excludes three escaping colours. -/
theorem not_threeEscaping_of_two_tails (X : Type*) [TopologicalSpace X]
    (h : ∀ K : Set X, IsCompact K →
      ∃ L A B : Set X, IsCompact L ∧ K ⊆ L ∧
        IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = Lᶜ) :
    ¬ ThreeEscapingColours X := by
  classical
  rintro ⟨K,hK,c,hc,hEsc⟩
  obtain ⟨L,A,B,hL,hKL,hA,hB,hAB⟩ := h K hK
  have hAc : A ⊆ Kᶜ := fun x hx hKx =>
    (show x ∈ Lᶜ from hAB ▸ (Or.inl hx : x ∈ A ∪ B)) (hKL hKx)
  have hBc : B ⊆ Kᶜ := fun x hx hKx =>
    (show x ∈ Lᶜ from hAB ▸ (Or.inr hx : x ∈ A ∪ B)) (hKL hKx)
  choose x hxL hxC using hEsc L hL
  have hCover (i : Fin 3) : (x i).val ∈ A ∪ B := hAB.symm ▸ hxL i
  let tag (i : Fin 3) : Bool := if (x i).val ∈ A then true else false
  have hinj : Injective tag := by
    intro i j hij
    by_cases hi : (x i).val ∈ A <;> by_cases hj : (x j).val ∈ A
    · exact (hxC i).symm.trans ((colour_eq_on_preconnected hA hAc c hc _ _ hi hj).trans (hxC j))
    · simp only [tag,if_pos hi,if_neg hj,Bool.true_eq_false] at hij
    · simp only [tag,if_neg hi,if_pos hj,Bool.false_eq_true] at hij
    · have hib := (hCover i).resolve_left hi
      have hjb := (hCover j).resolve_left hj
      exact (hxC i).symm.trans ((colour_eq_on_preconnected hB hBc c hc _ _ hib hjb).trans (hxC j))
  have hc' := Fintype.card_le_of_injective tag hinj
  simp at hc'

/-- The genuine topological cylinder (or any compact preconnected
cross section) has no three escaping colours. -/
theorem not_threeEscapingColours_real_prod {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y] :
    ¬ ThreeEscapingColours (ℝ × Y) := by
  apply not_threeEscaping_of_two_tails
  intro K hK
  obtain ⟨r,hr,hKr⟩ := (hK.image (continuous_fst : Continuous (Prod.fst : ℝ × Y → ℝ))).isBounded.subset_ball_lt 0 (0 : ℝ)
  let L : Set (ℝ × Y) := Icc (-r) r ×ˢ univ
  let A : Set (ℝ × Y) := Iio (-r) ×ˢ univ
  let B : Set (ℝ × Y) := Ioi r ×ˢ univ
  refine ⟨L,A,B,isCompact_Icc.prod isCompact_univ,?_,
    isPreconnected_Iio.prod isPreconnected_univ,isPreconnected_Ioi.prod isPreconnected_univ,?_⟩
  · intro x hx
    have h := hKr (mem_image_of_mem Prod.fst hx)
    rw [Real.ball_eq_Ioo] at h
    exact ⟨⟨(by linarith [h.1]),(by linarith [h.2])⟩,mem_univ _⟩
  · ext x
    simp only [A,B,L,mem_union,mem_prod,mem_Iio,mem_Ioi,mem_Icc,mem_univ,and_true,
      mem_compl_iff,not_and_or,not_le]

/-- Two preconnected sets already cover the entire outside of a square
in the real plane. Hence the plane does not have three escaping colours. -/
theorem not_threeEscapingColours_real_plane : ¬ ThreeEscapingColours (ℝ × ℝ) := by
  apply not_threeEscaping_of_two_tails
  intro K hK
  obtain ⟨r,hr,hKr⟩ := hK.isBounded.subset_ball_lt 0 ((0 : ℝ),(0 : ℝ))
  let L : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  let W : Set (ℝ × ℝ) := Iio (-r) ×ˢ univ
  let E : Set (ℝ × ℝ) := Ioi r ×ˢ univ
  let N : Set (ℝ × ℝ) := univ ×ˢ Ioi r
  let S : Set (ℝ × ℝ) := univ ×ˢ Iio (-r)
  have hW : IsPreconnected W := isPreconnected_Iio.prod isPreconnected_univ
  have hE : IsPreconnected E := isPreconnected_Ioi.prod isPreconnected_univ
  have hN : IsPreconnected N := isPreconnected_univ.prod isPreconnected_Ioi
  have hS : IsPreconnected S := isPreconnected_univ.prod isPreconnected_Iio
  let A := (W ∪ N) ∪ E
  have hWN : IsPreconnected (W ∪ N) :=
    hW.union (-r-1,r+1) (show (-r-1,r+1) ∈ W from ⟨by change -r-1 < -r; linarith,mem_univ _⟩)
      (show (-r-1,r+1) ∈ N from ⟨mem_univ _,by change r < r+1; linarith⟩) hN
  have hA : IsPreconnected A :=
    hWN.union (r+1,r+1)
      (Or.inr (show (r+1,r+1) ∈ N from ⟨mem_univ _,by change r < r+1; linarith⟩))
      (show (r+1,r+1) ∈ E from ⟨by change r < r+1; linarith,mem_univ _⟩) hE
  refine ⟨L,A,S,isCompact_Icc.prod isCompact_Icc,?_,hA,hS,?_⟩
  · intro x hx
    have h := hKr hx
    rw [← ball_prod_same, Real.ball_eq_Ioo] at h
    have h' : x ∈ Ioo (0-r) (0+r) ×ˢ Ioo (0-r) (0+r) := by
      simpa only [Real.ball_eq_Ioo] using h
    exact ⟨⟨by linarith [h'.1.1],by linarith [h'.1.2]⟩,
      ⟨by linarith [h'.2.1],by linarith [h'.2.2]⟩⟩
  · ext x
    simp only [A,W,N,E,S,L,mem_union,mem_prod,mem_Iio,mem_Ioi,mem_Icc,mem_univ,
      and_true,true_and,mem_compl_iff,not_and_or,not_le]
    tauto

end CannasHarness.Smooth.Ch18EndObstruction
