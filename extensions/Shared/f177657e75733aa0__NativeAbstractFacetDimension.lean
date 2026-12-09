import CannasHarness.NativeAbstractGlobalHalfspaces
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n : ℕ}

/-- Saturating any of the actual negative dual covectors gives a genuine
codimension-one face, not just a redundant supporting inequality. -/
theorem nativeAbstractOutwardRow_isFacet
    (s : Finset (Fin n → ℝ)) (p : Fin n → ℝ)
    (hp : p ∈ (convexHull ℝ (s : Set (Fin n → ℝ))).extremePoints ℝ)
    (edges : Fin n ≃ {e : Set (Fin n → ℝ) //
      IsEdge (convexHull ℝ (s : Set (Fin n → ℝ))) e ∧ p ∈ e})
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • (fun j ↦ (b i j : ℝ)))
    (i : Fin n) :
    let K := convexHull ℝ (s : Set (Fin n → ℝ))
    let f := nativeAbstractRowEval (nativeAbstractOutwardRow b i)
    IsFacet K {x ∈ K | f x = f p} := by
  classical
  let K := convexHull ℝ (s : Set (Fin n → ℝ))
  let f := nativeAbstractRowEval (nativeAbstractOutwardRow b i)
  let A := {x ∈ K | f x = f p}
  let u (j : Fin n) : Fin n → ℝ := fun k ↦ (b j k : ℝ)
  have hAp : p ∈ A := ⟨hp.1,rfl⟩
  have hf (j : Fin n) : f (u j) = if j = i then -1 else 0 :=
    nativeAbstractOutwardRow_eval b i j
  have hfi : f (u i) = -1 := by rw [hf,if_pos rfl]
  have hfne : f ≠ 0 := by
    intro he
    simp [he] at hfi
  have hsup (x : Fin n → ℝ) (hx : x ∈ K) : f x ≤ f p :=
    nativeAbstractOutwardRow_supports s p hp edges b hb i x hx
  have hE : IsExposed ℝ K A := by
    intro h
    refine ⟨LinearMap.toContinuousLinearMap f, ?_⟩
    ext x
    change (x ∈ K ∧ f x = f p) ↔ (x ∈ K ∧ ∀ z ∈ K, f z ≤ f x)
    exact and_congr_right fun hx ↦ ⟨fun he z hz ↦ he ▸ hsup z hz,
      fun hmax ↦ le_antisymm (hsup x hx) (hmax p hp.1)⟩
  have hspan : vectorSpan ℝ A = LinearMap.ker f := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hAp]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      change f (q - p) = 0
      rw [map_sub, hq.2,sub_self]
    · let g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        LinearMap.id + f.smulRight (u i)
      let B := Submodule.span ℝ ((fun q : Fin n → ℝ ↦ q -ᵥ p) '' A)
      have hu (j : Fin n) (hj : j ≠ i) : u j ∈ B := by
        obtain ⟨q,t,hq,ht,heq⟩ := hb j
        have hqA : q ∈ A := by
          refine ⟨(edges j).property.1.2.1.1 hq, ?_⟩
          rw [heq,map_add,map_smul, show (fun k ↦ (b j k : ℝ)) = u j from rfl,
            hf,if_neg hj,smul_zero,add_zero]
        have he : q -ᵥ p = t • u j := by
          change q - p = t • u j
          rw [heq]
          abel
        have hqB : q -ᵥ p ∈ B := Submodule.subset_span ⟨q,hqA,rfl⟩
        rw [he] at hqB
        have hh := Submodule.smul_mem B t⁻¹ hqB
        rwa [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hh
      have hg (z : Fin n → ℝ) : g z = z + f z • u i := by rfl
      have hall : Submodule.span ℝ (range u) ≤ Submodule.comap g B := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change g (u j) ∈ B
        rw [hg, hf]
        by_cases hj : j = i
        · subst j
          rw [if_pos rfl,neg_one_smul,add_neg_cancel]
          exact B.zero_mem
        · rw [if_neg hj,zero_smul,add_zero]
          exact hu j hj
      rw [nativeAbstractEdgeBasis_span b] at hall
      intro z hz
      change f z = 0 at hz
      have hgz : g z ∈ B := hall (Submodule.mem_top : z ∈ (⊤ : Submodule ℝ (Fin n → ℝ)))
      rwa [hg,hz,zero_smul,add_zero] at hgz
  refine ⟨hE.convex (convex_convexHull ℝ _),hE.isExtreme,?_⟩
  rw [hspan,Module.Dual.finrank_ker_add_one_of_ne_zero hfne]
  simp

end CannasHarness.Delzant
