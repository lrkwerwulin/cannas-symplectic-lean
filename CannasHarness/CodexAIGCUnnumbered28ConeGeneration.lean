import CannasHarness.CodexAIGCUnnumbered28RayFace
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology

/-! §28.3, printed page 180: generation of the actual Delzant tangent cone. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

open Set

namespace CannasHarness.Delzant
variable {d n : ℕ}

/-- A Delzant edge, scaled to lie in the unit-height slice at the vertex. -/
def ch28NormalizedEdge (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p : Fin n → ℝ) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) : Fin n → ℝ :=
  (ch28ActiveHeight v bounds p (ch28CastVector (b i)))⁻¹ • ch28CastVector (b i)

/-- Actual Delzant edge data identify the normalized tangent slice with
the convex hull of the normalized primitive edge directions. -/
theorem ch28ActiveHeightSlice_eq_convexHull_of_edges
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (p : Fin n → ℝ)
    (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (edges : Fin n ≃ {e : Set (Fin n → ℝ) // IsEdge (halfspacePolytope v bounds) e ∧ p ∈ e})
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • ch28CastVector (b i)) :
    ch28ActiveHeightSlice v bounds p = convexHull ℝ (range (ch28NormalizedEdge v bounds p b)) := by
  let S := ch28ActiveHeightSlice v bounds p
  let H := ch28ActiveHeight v bounds p
  let e (i : Fin n) := ch28CastVector (b i)
  let en := ch28NormalizedEdge v bounds p b
  have he (i) : e i ∈ ch28ActiveDirectionCone v bounds p := by
    obtain ⟨q,t,hq,ht,rfl⟩ := hb i
    exact ch28ActiveDirectionCone_of_step v bounds p _ t ht
      ((edges i).property.1.2.1.subset hq)
  have hne (i) : e i ≠ 0 := by
    intro E
    apply b.ne_zero i
    funext j
    have Ej := congrFun E j
    change ((b i j : ℤ) : ℝ) = 0 at Ej
    exact_mod_cast Ej
  have hpos (i) : 0 < H (e i) :=
    ch28ActiveHeight_pos_of_mem v bounds p (e i) hp (he i) (hne i)
  have hnormal (i) : en i ∈ S := by
    change (H (e i))⁻¹ • e i ∈ S
    refine ⟨ch28ActiveDirectionCone_smul v bounds p _ _ (inv_nonneg.mpr (hpos i).le) (he i), ?_⟩
    change ch28ActiveHeight v bounds p ((H (e i))⁻¹ • e i) = 1
    rw [ch28ActiveHeight_smul]
    exact inv_mul_cancel₀ (hpos i).ne'
  have hExt : S.extremePoints ℝ ⊆ range en := by
    intro x hx
    let F := ch28ForwardRayFace v bounds p x
    let E : {e : Set (Fin n → ℝ) // IsEdge (halfspacePolytope v bounds) e ∧ p ∈ e} :=
      ⟨F, ch28ForwardRayFace_isEdge v bounds p x hp hx⟩
    let i := edges.symm E
    have hEi : (edges i).1 = F := congrArg Subtype.val (edges.apply_symm_apply E)
    obtain ⟨q,t,hq,ht,hqt⟩ := hb i
    rw [hEi] at hq
    obtain ⟨s, -, hqs⟩ := hq.2
    have herr : t • e i = s • x := add_left_cancel (hqt.symm.trans hqs)
    have hx1 : H x = 1 := hx.1.2
    have hh : t * H (e i) = s := by
      have hh' := congrArg (ch28ActiveHeight v bounds p) herr
      rw [ch28ActiveHeight_smul, ch28ActiveHeight_smul] at hh'
      change t * H (e i) = s * H x at hh'
      rwa [hx1, mul_one] at hh'
    refine ⟨i, ?_⟩
    change (H (e i))⁻¹ • e i = x
    apply (smul_right_injective _ (ne_of_gt (mul_pos ht (hpos i))))
    change (t * H (e i)) • ((H (e i))⁻¹ • e i) = (t * H (e i)) • x
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos i).ne', mul_one, herr, hh]
  apply Subset.antisymm
  · calc
      S = closure (convexHull ℝ (S.extremePoints ℝ)) :=
        (closure_convexHull_extremePoints
          (ch28ActiveHeightSlice_isCompact v bounds p hp)
          (ch28ActiveHeightSlice_convex v bounds p)).symm
      _ ⊆ closure (convexHull ℝ (range en)) := closure_mono (convexHull_mono hExt)
      _ = convexHull ℝ (range en) :=
        ((Set.finite_range en).isCompact_convexHull ℝ).isClosed.closure_eq
  · exact convexHull_min (range_subset_iff.mpr hnormal) (ch28ActiveHeightSlice_convex v bounds p)

/-- The normalized slice in ambient dimension zero is empty. -/
theorem ch28ActiveHeightSlice_fin_zero (v : Fin d → Fin 0 → ℤ) (bounds : Fin d → ℝ)
    (p : Fin 0 → ℝ) : ch28ActiveHeightSlice v bounds p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ex : x = 0 := Subsingleton.elim _ _
  have h := hx.2
  change ch28ActiveHeight v bounds p x = 1 at h
  have h0 : ch28ActiveHeight v bounds p 0 = 0 := by
    simpa using ch28ActiveHeight_smul v bounds p x 0
  rw [ex, h0] at h
  exact zero_ne_one h

/-- The entire active tangent cone is the set of nonnegative linear
combinations of the actual primitive integral Delzant edge vectors. -/
theorem ch28ActiveDirectionCone_iff_nonneg_sum_of_edges
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (p : Fin n → ℝ)
    (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (edges : Fin n ≃ {e : Set (Fin n → ℝ) // IsEdge (halfspacePolytope v bounds) e ∧ p ∈ e})
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • ch28CastVector (b i))
    (x : Fin n → ℝ) :
    x ∈ ch28ActiveDirectionCone v bounds p ↔
      ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i • ch28CastVector (b i)) = x := by
  let H := ch28ActiveHeight v bounds p
  let e (i : Fin n) := ch28CastVector (b i)
  have he (i) : e i ∈ ch28ActiveDirectionCone v bounds p := by
    obtain ⟨q,t,hq,ht,rfl⟩ := hb i
    exact ch28ActiveDirectionCone_of_step v bounds p _ t ht
      ((edges i).property.1.2.1.subset hq)
  have hpos (i) : 0 < H (e i) := by
    apply ch28ActiveHeight_pos_of_mem v bounds p (e i) hp (he i)
    intro E
    apply b.ne_zero i
    funext j
    have Ej := congrFun E j
    change ((b i j : ℤ) : ℝ) = 0 at Ej
    exact_mod_cast Ej
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
      simp [hx0]
    have hh := ch28ActiveHeight_pos_of_mem v bounds p x hp hx hx0
    let y := (H x)⁻¹ • x
    have hy : y ∈ ch28ActiveHeightSlice v bounds p := by
      refine ⟨ch28ActiveDirectionCone_smul v bounds p _ _ (inv_nonneg.mpr hh.le) hx, ?_⟩
      change H ((H x)⁻¹ • x) = 1
      exact (ch28ActiveHeight_smul v bounds p x _).trans (inv_mul_cancel₀ hh.ne')
    rw [ch28ActiveHeightSlice_eq_convexHull_of_edges v bounds p hp edges b hb,
      convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s,w,hw,hs,hy⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hy
    let a (i : Fin n) := if i ∈ s then H x * (w i * (H (e i))⁻¹) else 0
    refine ⟨a, fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ s
      · simpa only [a, if_pos hi] using mul_nonneg hh.le (mul_nonneg (hw i hi) (inv_nonneg.mpr (hpos i).le))
      · simp [a, hi]
    · change (∑ i, a i • e i) = x
      have hsum : (∑ i ∈ s, a i • e i) = ∑ i, a i • e i :=
        Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [a, hi])
      rw [← hsum]
      calc
        _ = H x • ∑ i ∈ s, w i • ch28NormalizedEdge v bounds p b i := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp [a, hi, ch28NormalizedEdge, e, H, smul_smul]
        _ = x := by rw [hy]; change H x • ((H x)⁻¹ • x) = x
                    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  · rintro ⟨a,ha,rfl⟩ i hi
    have HE : dualProjection v (∑ j, a j • e j) i = ∑ j, a j * dualProjection v (e j) i := by
      simp only [dualProjection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    change dualProjection v (∑ j, a j • e j) i ≤ 0
    rw [HE]
    exact Finset.sum_nonpos (fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha j) (he j i hi))

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch28ActiveHeightSlice_eq_convexHull_of_edges
#print axioms CannasHarness.Delzant.ch28ActiveHeightSlice_fin_zero

#print axioms CannasHarness.Delzant.ch28ActiveDirectionCone_iff_nonneg_sum_of_edges
