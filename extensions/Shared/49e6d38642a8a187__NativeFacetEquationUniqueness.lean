import CannasHarness.NativeFacetDedup
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n : ℕ}

/-- The archived primitive condition is exactly strong enough to build
an integer vector on which the row evaluates to 1. -/
theorem nativePrimitiveRow_exists_bezout (u : Fin n → ℤ)
    (hu : ∀ k : ℤ, (∃ v : Fin n → ℤ, u = k • v) → k = 1 ∨ k = -1) :
    ∃ a : Fin n → ℤ, ∑ j, a j * u j = 1 := by
  classical
  let I : Ideal ℤ := Ideal.span (range u)
  let k := Submodule.IsPrincipal.generator I
  have hk : Ideal.span {k} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hd (j : Fin n) : k ∣ u j := by
    apply Ideal.mem_span_singleton.mp
    rw [hk]
    exact Ideal.subset_span (mem_range_self j)
  choose v hv using hd
  have huv : u = k • v := funext hv
  have hunit : IsUnit k := Int.isUnit_iff.mpr (hu k ⟨v,huv⟩)
  have hItop : I = ⊤ := hk ▸ Ideal.span_singleton_eq_top.mpr hunit
  have ho : (1 : ℤ) ∈ Submodule.span ℤ (range u) := by
    change (1 : ℤ) ∈ I
    simp [hItop]
  simpa only [smul_eq_mul] using (Submodule.mem_span_range_iff_exists_fun ℤ).mp ho

private theorem nativeAbstractRowEval_coordinate (u : Fin n → ℤ) (j : Fin n) :
    nativeAbstractRowEval u (Pi.single j 1) = (u j : ℝ) := by
  classical
  change ∑ k, ((Pi.single j (1 : ℝ)) : Fin n → ℝ) k * (u k : ℝ) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · simp

/-- Positive real rescaling cannot change a primitive integral row into
a different primitive integral row. -/
theorem nativePrimitiveRow_eq_of_pos_scale (u v : Fin n → ℤ)
    (hu : ∀ k : ℤ, (∃ w : Fin n → ℤ, u = k • w) → k = 1 ∨ k = -1)
    (hv : ∀ k : ℤ, (∃ w : Fin n → ℤ, v = k • w) → k = 1 ∨ k = -1)
    (r : ℝ) (hr : 0 < r)
    (he : ∀ j, (v j : ℝ) = r * (u j : ℝ)) : v = u ∧ r = 1 := by
  obtain ⟨a,ha⟩ := nativePrimitiveRow_exists_bezout u hu
  let k : ℤ := ∑ j, a j * v j
  have hka : (k : ℝ) = r := by
    calc
      (k : ℝ) = ∑ j, (a j : ℝ) * (v j : ℝ) := by simp [k]
      _ = r * ∑ j, (a j : ℝ) * (u j : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [he j]
        ring
      _ = r := by
        have h1 : (∑ j, (a j : ℝ) * (u j : ℝ)) = 1 := by exact_mod_cast ha
        rw [h1,mul_one]
  have hvu : v = k • u := by
    funext j
    have h : (v j : ℝ) = (k : ℝ) * (u j : ℝ) := by rw [hka,he]
    exact_mod_cast h
  rcases hv k ⟨u,hvu⟩ with heq | heq
  · rw [heq,one_smul] at hvu
    rw [heq,Int.cast_one] at hka
    exact ⟨hvu,hka.symm⟩
  · have hneg : (k : ℝ) < 0 := by rw [heq]; norm_num
    exact (not_lt_of_ge hr.le (hka ▸ hneg)).elim

/-- Primitive integer outward equations realizing the same genuine
facet of the same polytope have identical normals and constants. -/
theorem nativeFacet_primitiveEquation_unique
    {K F : Set (Fin n → ℝ)} (hF : IsFacet K F) (hne : F.Nonempty) (hp : F ≠ K)
    (u v : Fin n → ℤ) (a b : ℝ)
    (hu : ∀ k : ℤ, (∃ w : Fin n → ℤ, u = k • w) → k = 1 ∨ k = -1)
    (hv : ∀ k : ℤ, (∃ w : Fin n → ℤ, v = k • w) → k = 1 ∨ k = -1)
    (hU : ∀ x ∈ K, nativeAbstractRowEval u x ≤ a)
    (hV : ∀ x ∈ K, nativeAbstractRowEval v x ≤ b)
    (hfu : F = {x ∈ K | nativeAbstractRowEval u x = a})
    (hfv : F = {x ∈ K | nativeAbstractRowEval v x = b}) :
    u = v ∧ a = b := by
  let f := nativeAbstractRowEval u
  let g := nativeAbstractRowEval v
  obtain ⟨p,hpF⟩ := hne
  have hnsub : ¬K ⊆ F := fun h ↦ hp (Subset.antisymm hF.2.1.subset h)
  obtain ⟨q,hq,hqF⟩ := not_subset.mp hnsub
  have hfp : f p = a := (hfu ▸ hpF).2
  have hgp : g p = b := (hfv ▸ hpF).2
  have hfq : f q < a := lt_of_le_of_ne (hU q hq) (fun h ↦ hqF (hfu.symm ▸ ⟨hq,h⟩))
  have hgq : g q < b := lt_of_le_of_ne (hV q hq) (fun h ↦ hqF (hfv.symm ▸ ⟨hq,h⟩))
  let w := q-p
  have hfw : f w < 0 := by rw [show w = q-p from rfl,map_sub,hfp,sub_neg]; exact hfq
  have hgw : g w < 0 := by rw [show w = q-p from rfl,map_sub,hgp,sub_neg]; exact hgq
  have hfne : f ≠ 0 := by intro h; simp [h] at hfw
  have hgne : g ≠ 0 := by intro h; simp [h] at hgw
  have hk : f.ker = g.ker :=
    (nativeFacet_vectorSpan_eq_ker hF f a hfne (fun _ hx ↦ (hfu ▸ hx).2)).symm.trans
      (nativeFacet_vectorSpan_eq_ker hF g b hgne (fun _ hx ↦ (hfv ▸ hx).2))
  let r := g w / f w
  have hr : 0 < r := div_pos_of_neg_of_neg hgw hfw
  have he (x : Fin n → ℝ) : g x = r * f x := by
    let c := f x / f w
    have hx : x - c • w ∈ f.ker := by
      change f (x - c • w) = 0
      rw [map_sub,map_smul,smul_eq_mul,show c * f w = f x from div_mul_cancel₀ _ hfw.ne,sub_self]
    rw [hk] at hx
    change g (x - c • w) = 0 at hx
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hx
    rw [hx]
    dsimp only [c,r]
    ring
  have hcoord (j : Fin n) : (v j : ℝ) = r * (u j : ℝ) := by
    have h := he (Pi.single j 1)
    change nativeAbstractRowEval v (Pi.single j 1) = r * nativeAbstractRowEval u (Pi.single j 1) at h
    simpa only [nativeAbstractRowEval_coordinate] using h
  obtain ⟨heq,hr1⟩ := nativePrimitiveRow_eq_of_pos_scale u v hu hv r hr hcoord
  exact ⟨heq.symm,by rw [← hfp, ← hgp,he,hr1,one_mul]⟩

end CannasHarness.Delzant
