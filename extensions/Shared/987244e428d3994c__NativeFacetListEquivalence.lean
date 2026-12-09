import CannasHarness.NativeFacetEquationUniqueness
import CannasHarness.NativeAbstractFacetPresentation

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant

/-- The genuine facets fix the primitive outward inequality list uniquely
up to its finite indexing equivalence. The low-dimensional legacy empty
row is deliberately not part of this uniqueness statement. -/
theorem nativeAbstractDelzant_facetLists_equiv {n d d' : ℕ}
    {K : Set (Fin n → ℝ)} (hD : IsDelzant K)
    (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ)
    (w : Fin d' → Fin n → ℤ) (b : Fin d' → ℝ)
    (hK₁ : K = halfspacePolytope v c) (hK₂ : K = halfspacePolytope w b)
    (hi₁ : Function.Injective (fun i : Fin d ↦ {x ∈ K | dualProjection v x i = c i}))
    (hi₂ : Function.Injective (fun j : Fin d' ↦ {x ∈ K | dualProjection w x j = b j}))
    (hf₁ : ∀ F : Set (Fin n → ℝ), F ∈ range (fun i : Fin d ↦
        {x ∈ K | dualProjection v x i = c i}) ↔ IsFacet K F ∧ F.Nonempty)
    (hf₂ : ∀ F : Set (Fin n → ℝ), F ∈ range (fun j : Fin d' ↦
        {x ∈ K | dualProjection w x j = b j}) ↔ IsFacet K F ∧ F.Nonempty)
    (hp₁ : ∀ (i : Fin d) (k : ℤ), (∃ a : Fin n → ℤ, v i = k • a) → k = 1 ∨ k = -1)
    (hp₂ : ∀ (j : Fin d') (k : ℤ), (∃ a : Fin n → ℤ, w j = k • a) → k = 1 ∨ k = -1) :
    ∃ e : Fin d ≃ Fin d', ∀ i, v i = w (e i) ∧ c i = b (e i) := by
  classical
  let A (i : Fin d) := {x ∈ K | dualProjection v x i = c i}
  let B (j : Fin d') := {x ∈ K | dualProjection w x j = b j}
  have hR : range A = range B := by
    ext F
    exact (hf₁ F).trans (hf₂ F).symm
  let e := (Equiv.ofInjective A hi₁).trans ((Equiv.setCongr hR).trans (Equiv.ofInjective B hi₂).symm)
  refine ⟨e, fun i ↦ ?_⟩
  have he : A i = B (e i) := by
    have hh := (Equiv.ofInjective B hi₂).apply_symm_apply (Equiv.setCongr hR ((Equiv.ofInjective A hi₁) i))
    exact (congrArg Subtype.val hh).symm
  obtain ⟨hF, hne⟩ := (hf₁ (A i)).mp (mem_range_self i)
  have hproper : A i ≠ K := by
    intro h
    have hn := hF.2.2
    rw [h,nativeAbstractDelzant_vectorSpan_top hD,finrank_top,Module.finrank_pi,Fintype.card_fin] at hn
    omega
  exact nativeFacet_primitiveEquation_unique hF hne hproper (v i) (w (e i)) (c i) (b (e i))
    (hp₁ i) (hp₂ (e i)) (fun x hx ↦ (hK₁ ▸ hx) i) (fun x hx ↦ (hK₂ ▸ hx) (e i)) rfl he

end CannasHarness.Delzant
