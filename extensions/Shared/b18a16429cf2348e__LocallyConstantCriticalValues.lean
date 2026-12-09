import CannasHarness.BaireHyperplanes
import Mathlib.Topology.Compactness.Compact

/-! Scalar critical charts give finitely many values on each compact
critical locus, hence a countable hyperplane cover when the directions are
countable. The chart conditions themselves remain explicit. -/
set_option autoImplicit false
open Set

namespace CannasHarness.LocallyConstantCriticalValues

theorem finite_image_of_local_constancy
    {X Y : Type*} [TopologicalSpace X] (S : Set X) (hs : IsCompact S) (f : X → Y)
    (h : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ q ∈ S ∩ U, f q = f x) :
    (f '' S).Finite := by
  classical
  have hx (x : S) := h x.val x.property
  choose U hU hxU hconst using hx
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hxs
    exact mem_iUnion.mpr ⟨⟨x,hxs⟩,hxU ⟨x,hxs⟩⟩
  obtain ⟨s, hsub⟩ := hs.elim_finite_subcover U hU hcover
  refine (s.finite_toSet.image (fun x : S ↦ f x.val)).subset ?_
  rintro _ ⟨x,hxs,rfl⟩
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hsub hxs)
  exact ⟨q,hq,(hconst q x ⟨hxs,hxq⟩).symm⟩

theorem dense_compl_from_compact_critical_loci
    {X Y I : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [BaireSpace Y] [Countable I] (f : X → Y) (A : I → Set X)
    (l : I → Y →L[ℝ] ℝ) (hn : ∀ i, l i ≠ 0) (hA : ∀ i, IsCompact (A i))
    (hloc : ∀ i, ∀ x ∈ A i,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ q ∈ A i ∩ U, l i (f q) = l i (f x))
    (Bad : Set Y)
    (hbad : ∀ y ∈ Bad, ∃ i, l i y ∈ (fun x ↦ l i (f x)) '' A i) :
    Dense Badᶜ := by
  let T (i : I) : Set ℝ := (fun x ↦ l i (f x)) '' A i
  have hT (i : I) : (T i).Finite :=
    finite_image_of_local_constancy (A i) (hA i) (fun x ↦ l i (f x)) (hloc i)
  letI (i : I) : Countable (T i) := (hT i).countable.to_subtype
  let J := Σ i : I, T i
  let l' (j : J) : Y →L[ℝ] ℝ := l j.1
  let c' (j : J) : ℝ := j.2.val
  refine BaireHyperplanes.dense_compl_hyperplane_cover Bad l' c' (fun j ↦ hn j.1) ?_
  intro y hy
  obtain ⟨i,hi⟩ := hbad y hy
  exact mem_iUnion.mpr ⟨⟨i,⟨l i y,hi⟩⟩,rfl⟩

end CannasHarness.LocallyConstantCriticalValues
