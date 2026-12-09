import CannasHarness.NativeAbstractEdgeGeneration
import CannasHarness.CodexAIGCUnnumbered28NormalBasis

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n : ℕ}

/-- The outward integral covector dual to edge i, with value −1 on that
edge's generator and zero on the rest. -/
def nativeAbstractOutwardRow (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    Fin n → ℤ := (ch28EdgeEvaluation b).symm (Pi.single i (-1))

def nativeAbstractRowEval (u : Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j * (u j : ℝ)
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
    RingHom.id_apply]

theorem nativeAbstractOutwardRow_eval
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i j : Fin n) :
    nativeAbstractRowEval (nativeAbstractOutwardRow b i) (fun k ↦ (b j k : ℝ)) =
        if j = i then -1 else 0 := by
  have he := congrFun ((ch28EdgeEvaluation b).apply_symm_apply (Pi.single i (-1))) j
  change ch28EdgeEvaluation b (nativeAbstractOutwardRow b i) j = _ at he
  have e : nativeAbstractRowEval (nativeAbstractOutwardRow b i) (fun k ↦ (b j k : ℝ)) =
      (ch28EdgeEvaluation b (nativeAbstractOutwardRow b i) j : ℝ) := by
    rw [ch28EdgeEvaluation_apply]
    simp only [nativeAbstractRowEval, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul]
  rw [e,he]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem nativeAbstractOutwardRow_primitive
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) (k : ℤ)
    (h : ∃ u : Fin n → ℤ, nativeAbstractOutwardRow b i = k • u) : k = 1 ∨ k = -1 := by
  obtain ⟨u,hu⟩ := h
  have he := congrFun ((ch28EdgeEvaluation b).apply_symm_apply (Pi.single i (-1))) i
  change ch28EdgeEvaluation b (nativeAbstractOutwardRow b i) i = _ at he
  rw [hu,map_smul] at he
  have hm : k * ch28EdgeEvaluation b u i = -1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] using he
  exact Int.isUnit_iff.mp (isUnit_of_dvd_unit ⟨_,hm.symm⟩ isUnit_neg_one)

theorem nativeAbstractVertex_supporting_iff_edge_nonpos
    (s : Finset (Fin n → ℝ)) (p : Fin n → ℝ)
    (hp : p ∈ (convexHull ℝ (s : Set (Fin n → ℝ))).extremePoints ℝ)
    (edges : Fin n ≃ {e : Set (Fin n → ℝ) //
      IsEdge (convexHull ℝ (s : Set (Fin n → ℝ))) e ∧ p ∈ e})
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • (fun j ↦ (b i j : ℝ)))
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (∀ x ∈ convexHull ℝ (s : Set (Fin n → ℝ)), f x ≤ f p) ↔
      ∀ i : Fin n, f (fun j ↦ (b i j : ℝ)) ≤ 0 := by
  rw [nativePolytopeTangentDirections_supporting_iff]
  constructor
  · intro h i
    obtain ⟨q,t,hq,ht,rfl⟩ := hb i
    exact h _ ⟨t,ht,(edges i).property.1.2.1.1 hq⟩
  · intro h x hx
    obtain ⟨a,ha,rfl⟩ := (nativeAbstractVertex_radial_iff_nonneg_sum s p hp edges b hb x).mp hx
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_nonpos (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha i) (h i))

/-- The actual primitive integral inequality is valid on the entire abstract
polytope and passes through the chosen vertex. -/
theorem nativeAbstractOutwardRow_supports
    (s : Finset (Fin n → ℝ)) (p : Fin n → ℝ)
    (hp : p ∈ (convexHull ℝ (s : Set (Fin n → ℝ))).extremePoints ℝ)
    (edges : Fin n ≃ {e : Set (Fin n → ℝ) //
      IsEdge (convexHull ℝ (s : Set (Fin n → ℝ))) e ∧ p ∈ e})
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • (fun j ↦ (b i j : ℝ)))
    (i : Fin n) (x : Fin n → ℝ) (hx : x ∈ convexHull ℝ (s : Set (Fin n → ℝ))) :
    nativeAbstractRowEval (nativeAbstractOutwardRow b i) x ≤
      nativeAbstractRowEval (nativeAbstractOutwardRow b i) p := by
  apply (nativeAbstractVertex_supporting_iff_edge_nonpos s p hp edges b hb _).mpr _ _ hx
  intro j
  rw [nativeAbstractOutwardRow_eval]
  split <;> norm_num

end CannasHarness.Delzant
