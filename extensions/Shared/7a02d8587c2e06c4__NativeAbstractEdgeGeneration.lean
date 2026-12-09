import CannasHarness.CodexAIGCToric
import CannasHarness.NativeAbstractVertexSlice
import CannasHarness.NativeAbstractEdgeRay

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

/-- At any vertex of a finite polytope with the incident integral edge basis
of Definition 28.1, the radial tangent cone is exactly that basis's positive
cone. No facet or halfspace presentation is assumed. -/
theorem nativeAbstractVertex_radial_iff_nonneg_sum {n : ℕ}
    (s : Finset (Fin n → ℝ)) (p : Fin n → ℝ)
    (hp : p ∈ (convexHull ℝ (s : Set (Fin n → ℝ))).extremePoints ℝ)
    (edges : Fin n ≃ {e : Set (Fin n → ℝ) //
      IsEdge (convexHull ℝ (s : Set (Fin n → ℝ))) e ∧ p ∈ e})
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • (fun j ↦ (b i j : ℝ)))
    (x : Fin n → ℝ) :
    x ∈ nativePolytopeTangentDirections (convexHull ℝ (s : Set (Fin n → ℝ))) p ↔
      ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • (fun j ↦ (b i j : ℝ)) = x := by
  classical
  let K := convexHull ℝ (s : Set (Fin n → ℝ))
  obtain ⟨F,hF⟩ := nativeVertex_exists_height s p hp
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := F.toLinearMap
  let u (i : Fin n) : Fin n → ℝ := fun j ↦ (b i j : ℝ)
  let S := nativeRadialSlice K p f
  let N := {w | ∃ q ∈ s, q ≠ p ∧ (f (q - p))⁻¹ • (q - p) = w}
  have hN : N.Finite := by
    apply ((s.finite_toSet).image (fun q ↦ (f (q-p))⁻¹ • (q-p))).subset
    rintro w ⟨q,hq,_,he⟩
    exact ⟨q,hq,he⟩
  have hS : S = convexHull ℝ N := nativeVertex_tangent_slice_eq s p hp.1 f hF
  have hu (i : Fin n) : u i ∈ nativePolytopeTangentDirections K p := by
    obtain ⟨q,t,hq,ht,rfl⟩ := hb i
    exact ⟨t,ht,(edges i).property.1.2.1.1 hq⟩
  have hune (i : Fin n) : u i ≠ 0 := by
    intro h
    apply b.ne_zero i
    funext j
    have hj := congrFun h j
    change ((b i j : ℤ) : ℝ) = 0 at hj
    exact_mod_cast hj
  have hpos (i : Fin n) : 0 < f (u i) :=
    nativeVertex_height_pos_of_direction s p _ hp.1 f hF (hu i) (hune i)
  let z (i : Fin n) := (f (u i))⁻¹ • u i
  have hz (i : Fin n) : z i ∈ S := by
    refine ⟨nativeRadialDirection_smul hp.1 (hu i) _ (inv_nonneg.mpr (hpos i).le), ?_⟩
    change f ((f (u i))⁻¹ • u i) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hpos i).ne']
  have hExt : S.extremePoints ℝ ⊆ range z := by
    intro y hy
    let E := nativeForwardRaySection K p y
    have hfwd := nativeForwardRaySection_edge s p y hp f hF hy
    let e : {e : Set (Fin n → ℝ) // IsEdge K e ∧ p ∈ e} :=
      ⟨E, ⟨hfwd.1,hfwd.2.1,hfwd.2.2.1⟩,hfwd.2.2.2⟩
    let i := edges.symm e
    have hi : edges i = e := edges.apply_symm_apply e
    obtain ⟨q,t,hq,ht,heq⟩ := hb i
    rw [hi] at hq
    have hqE : q ∈ E := hq
    obtain ⟨r,hr,hrq⟩ := hqE.2
    have hvec : t • u i = r • y := add_left_cancel (heq.symm.trans hrq)
    have hrpos : 0 < r := by
      apply lt_of_le_of_ne hr
      intro h
      rw [← h, zero_smul] at hvec
      exact hune i ((smul_eq_zero.mp hvec).resolve_left ht.ne')
    have hy1 : f y = 1 := hy.1.2
    have hfvec := congrArg f hvec
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy1, mul_one] at hfvec
    refine ⟨i, ?_⟩
    change (f (u i))⁻¹ • u i = y
    calc
      _ = r⁻¹ • (t • u i) := by
        rw [← hfvec, mul_inv_rev, smul_smul]
        congr 1
        field_simp
      _ = y := by rw [hvec, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
  have hSlice : S = convexHull ℝ (range z) := by
    have hcompact : IsCompact S := hS.symm ▸ hN.isCompact_convexHull ℝ
    have hconv : Convex ℝ S := hS.symm ▸ convex_convexHull ℝ N
    apply Subset.antisymm
    · calc
        S = closure (convexHull ℝ (S.extremePoints ℝ)) :=
          (closure_convexHull_extremePoints hcompact hconv).symm
        _ ⊆ closure (convexHull ℝ (range z)) := closure_mono (convexHull_mono hExt)
        _ = _ := ((finite_range z).isCompact_convexHull ℝ).isClosed.closure_eq
    · exact convexHull_min (range_subset_iff.mpr hz) hconv
  have hComb := nativeConeSlice_eq_convexHull_normalized u f hpos
  change x ∈ nativePolytopeTangentDirections K p ↔
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • u i = x
  constructor
  · intro hx
    by_cases hzero : x = 0
    · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp [hzero]⟩
    have hposx := nativeVertex_height_pos_of_direction s p x hp.1 f hF hx hzero
    let y := (f x)⁻¹ • x
    have hy : y ∈ S := by
      refine ⟨nativeRadialDirection_smul hp.1 hx _ (inv_nonneg.mpr hposx.le), ?_⟩
      change f ((f x)⁻¹ • x) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hposx.ne']
    rw [hSlice, ← hComb] at hy
    obtain ⟨⟨a,ha,he⟩,_⟩ := hy
    refine ⟨fun i ↦ f x * a i, fun i ↦ mul_nonneg hposx.le (ha i), ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, he, y]
    rw [smul_smul,
      mul_inv_cancel₀ hposx.ne', one_smul]
  · rintro ⟨a,ha,rfl⟩
    let x := ∑ i, a i • u i
    have hfx : f x = ∑ i, a i * f (u i) := by
      simp only [x, map_sum, map_smul, smul_eq_mul]
    have hterm (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ a i * f (u i) :=
      mul_nonneg (ha i) (hpos i).le
    have hnn : 0 ≤ f x := hfx.symm ▸ Finset.sum_nonneg hterm
    rcases hnn.eq_or_lt with h0 | hxpos
    · have ha0 (i : Fin n) : a i = 0 := by
        have hh : ∑ i, a i * f (u i) = 0 := hfx.symm.trans h0.symm
        exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm).mp hh i
          (Finset.mem_univ i))).resolve_right (hpos i).ne'
      have hx0 : x = 0 := by simp [x,ha0]
      rw [show (∑ i, a i • u i) = 0 from hx0]
      exact ⟨1, one_pos, by simpa using hp.1⟩
    · let y := (f x)⁻¹ • x
      have hfy : f y = 1 := by
        change f ((f x)⁻¹ • x) = 1
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hxpos.ne']
      have hy : y ∈ S := by
        rw [hSlice, ← hComb]
        refine ⟨⟨fun i ↦ (f x)⁻¹ * a i, fun i ↦ mul_nonneg (inv_nonneg.mpr hxpos.le) (ha i), ?_⟩,hfy⟩
        simp only [mul_smul, ← Finset.smul_sum, x, y]
      have h := nativeRadialDirection_smul hp.1 hy.1 (f x) hxpos.le
      change f x • ((f x)⁻¹ • x) ∈ _ at h
      simpa only [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul] using h

end CannasHarness.Delzant
