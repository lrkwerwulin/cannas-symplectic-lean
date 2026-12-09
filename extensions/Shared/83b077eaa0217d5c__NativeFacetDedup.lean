import CannasHarness.NativeFacetCensus

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant

variable {n : ℕ}

/-- A nonzero linear functional exposing a facet has the vector span of
that facet as its kernel. -/
theorem nativeFacet_vectorSpan_eq_ker
    {K A : Set (Fin n → ℝ)} (hA : IsFacet K A)
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (hf : f ≠ 0)
    (hs : ∀ x ∈ A, f x = a) :
    vectorSpan ℝ A = LinearMap.ker f := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change f (x-y) = 0
    rw [map_sub,hs x hx,hs y hy,sub_self]
  · apply Nat.add_right_cancel (m := 1)
    rw [hA.2.2, Module.Dual.finrank_ker_add_one_of_ne_zero hf, Module.finrank_pi, Fintype.card_fin]

/-- Two valid cuts that saturate the same nonempty proper facet define
the same halfspace everywhere, not just on the polytope. -/
theorem nativeHalfspaces_eq_of_same_facet
    {K A : Set (Fin n → ℝ)} (hA : IsFacet K A) (hne : A.Nonempty) (hproper : A ≠ K)
    (f g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ)
    (hf : ∀ y ∈ K, f y ≤ a) (hg : ∀ y ∈ K, g y ≤ b)
    (hfs : A = {y ∈ K | f y = a}) (hgs : A = {y ∈ K | g y = b}) :
    {x | f x ≤ a} = {x | g x ≤ b} := by
  obtain ⟨p,hp⟩ := hne
  have hnsub : ¬K ⊆ A := fun z ↦ hproper (Subset.antisymm hA.2.1.subset z)
  obtain ⟨y,hy,hyA⟩ := not_subset.mp hnsub
  have hpfa : f p = a := (hfs ▸ hp).2
  have hpgb : g p = b := (hgs ▸ hp).2
  have hyf : f y < a := lt_of_le_of_ne (hf y hy) fun q ↦ hyA (hfs.symm ▸ ⟨hy,q⟩)
  have hyg : g y < b := lt_of_le_of_ne (hg y hy) fun q ↦ hyA (hgs.symm ▸ ⟨hy,q⟩)
  let w := y-p
  have hfw : f w < 0 := by simpa only [w,map_sub,hpfa,sub_neg] using hyf
  have hgw : g w < 0 := by simpa only [w,map_sub,hpgb,sub_neg] using hyg
  have hfne : f ≠ 0 := by intro h; simp [h] at hfw
  have hgne : g ≠ 0 := by intro h; simp [h] at hgw
  have hk : LinearMap.ker f = LinearMap.ker g :=
    (nativeFacet_vectorSpan_eq_ker hA f a hfne (fun _ h ↦ (hfs ▸ h).2)).symm.trans
      (nativeFacet_vectorSpan_eq_ker hA g b hgne (fun _ h ↦ (hgs ▸ h).2))
  have hsc : 0 < g w / f w := div_pos_of_neg_of_neg hgw hfw
  have he (z : Fin n → ℝ) : g z = (g w / f w) * f z := by
    let t := f z / f w
    have h : z - t • w ∈ LinearMap.ker f := by
      change f (z - t • w) = 0
      rw [map_sub,map_smul,smul_eq_mul,show t * f w = f z from div_mul_cancel₀ _ hfw.ne,sub_self]
    rw [hk] at h
    change g (z - t • w) = 0 at h
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
    rw [h]
    dsimp only [t]
    ring
  ext z
  change f z ≤ a ↔ g z ≤ b
  rw [← hpfa, ← hpgb, he z, he p]
  exact (mul_le_mul_iff_right₀ hsc).symm

/-- Duplicate saturated faces can be removed without changing the
intersection or changing any surviving row. -/
theorem nativeHalfspace_dedup {d : ℕ}
    (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (hfaces : ∀ i, IsFacet (halfspacePolytope v c)
      {x ∈ halfspacePolytope v c | dualProjection v x i = c i})
    (hne : ∀ i, ({x ∈ halfspacePolytope v c | dualProjection v x i = c i}).Nonempty)
    (hproper : ∀ i, {x ∈ halfspacePolytope v c | dualProjection v x i = c i} ≠
      halfspacePolytope v c) :
    ∃ (k : ℕ) (r : Fin k → Fin d),
      halfspacePolytope v c = halfspacePolytope (v ∘ r) (c ∘ r) ∧
      Function.Injective (fun j : Fin k ↦ {x ∈ halfspacePolytope v c |
        dualProjection v x (r j) = c (r j)}) ∧
      range (fun j : Fin k ↦ {x ∈ halfspacePolytope v c |
        dualProjection v x (r j) = c (r j)}) =
      range (fun i : Fin d ↦ {x ∈ halfspacePolytope v c | dualProjection v x i = c i}) := by
  classical
  let K := halfspacePolytope v c
  let A (i : Fin d) := {x ∈ K | dualProjection v x i = c i}
  let S := range A
  letI : Fintype S := (finite_range A).fintype
  let k := Fintype.card S
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  let r (j : Fin k) : Fin d := Classical.choose (e j).property
  have hr (j : Fin k) : A (r j) = (e j).val := Classical.choose_spec (e j).property
  refine ⟨k,r,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx j
      change dualProjection v x (r j) ≤ c (r j)
      exact hx (r j)
    · intro hx i
      let j := e.symm ⟨A i,mem_range_self i⟩
      have he : A (r j) = A i := by
        rw [hr]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨A i,mem_range_self i⟩)
      have hh := nativeHalfspaces_eq_of_same_facet (hfaces i) (hne i) (hproper i)
        (nativeAbstractRowEval (v i)) (nativeAbstractRowEval (v (r j))) (c i) (c (r j))
        (fun z hz ↦ hz i) (fun z hz ↦ hz (r j)) rfl he.symm
      have h := hx j
      change x ∈ {z | nativeAbstractRowEval (v (r j)) z ≤ c (r j)} at h
      rw [← hh] at h
      exact h
  · intro i j h
    change A (r i) = A (r j) at h
    rw [hr,hr] at h
    exact e.injective (Subtype.ext h)
  · change range (A ∘ r) = range A
    apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨r i,rfl⟩
    · intro F hF
      let j := e.symm ⟨F,hF⟩
      exact ⟨j,(hr j).trans (congrArg Subtype.val (e.apply_symm_apply ⟨F,hF⟩))⟩

end CannasHarness.Delzant
