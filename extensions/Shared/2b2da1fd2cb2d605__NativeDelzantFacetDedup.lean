import NativeDelzantFacetFromEdges

/-! Theorem 28.2 facet preparation. Genuine coincident row facets have
the same oriented primitive lattice covector, not just the same
hyperplane. Deduplication therefore preserves the actual polytope. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {n : ℕ}

private theorem integralCoordinate_value (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (i : Fin n) (u : Fin n → ℤ) :
    realCoordinate (realBasis b) i (fun j ↦ (u j : ℝ)) =
      ((∑ j, integralDualRow b i j * u j : ℤ) : ℝ) := by
  simp only [realCoordinate_apply,realBasis_repr_eq_dualRow,Int.cast_sum,Int.cast_mul]

/-- Exact equality of the actual integer covectors and support constants
for two representatives of the same genuine nonempty facet. -/
theorem actualRows_eq_of_same_facet {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (R : ActualIntegralEdgeData s) (k l : IntegralRowIndex s)
    (h : equalityFace (convexHull ℝ s) (actualRowValue R k) (actualRowBound R k) =
         equalityFace (convexHull ℝ s) (actualRowValue R l) (actualRowBound R l)) :
    actualOutwardRow R k = actualOutwardRow R l ∧ actualRowBound R k = actualRowBound R l := by
  let b := realBasis (R.basis k.1)
  let c := realBasis (R.basis l.1)
  let L := realCoordinate b k.2
  let M := realCoordinate c l.2
  have hb : L (b k.2) = 1 := by simp [L,realCoordinate_apply]
  have hc : M (c l.2) = 1 := by simp [M,realCoordinate_apply]
  have hk := vertexRowFace_vectorSpan_eq_ker k.1.1 k.1.property.1 b k.2
    (actualIntegralEdge_step_hull R k.1)
  have hl := vertexRowFace_vectorSpan_eq_ker l.1.1 l.1.property.1 c l.2
    (actualIntegralEdge_step_hull R l.1)
  have hFace : vertexRowFace s k.1.1 b k.2 = vertexRowFace s l.1.1 c l.2 := by
    simpa only [actualEqualityFace_eq_vertexRowFace,b,c] using h
  have hker : LinearMap.ker L = LinearMap.ker M :=
    hk.symm.trans ((congrArg (vectorSpan ℝ) hFace).trans hl)
  let a := M (b k.2)
  have hM (x : Fin n → ℝ) : M x = L x * a := by
    let z := x - L x • b k.2
    have hkz : z ∈ LinearMap.ker L := LinearMap.mem_ker.mpr (by
      simp only [z,map_sub,map_smul,hb,smul_eq_mul,mul_one,sub_self])
    have hmz : M z = 0 := LinearMap.mem_ker.mp (hker ▸ hkz)
    rw [show M z = M x - L x * a from by simp only [z,map_sub,map_smul,smul_eq_mul,a]] at hmz
    exact sub_eq_zero.mp hmz
  have ha_ne : a ≠ 0 := by
    intro h0
    have h' := hM (c l.2)
    rw [hc,h0,mul_zero] at h'
    exact one_ne_zero h'
  have hkp : k.1.1 ∈ vertexRowFace s l.1.1 c l.2 := by
    rw [← hFace]
    exact ⟨k.1.property.1,by simp⟩
  have hML : M (k.1.1 - l.1.1) = 0 := hkp.2
  obtain ⟨t,ht,htP⟩ := actualIntegralEdge_step_hull R k.1 k.2
  have hn : 0 ≤ M (k.1.1+t • b k.2-l.1.1) :=
    actualVertexCoordinates_nonneg hs l.1.1 l.1.property c (actualIntegralEdge_incidence R l.1)
      _ htP l.2
  have he : k.1.1+t • b k.2-l.1.1 = (k.1.1-l.1.1)+t • b k.2 := by abel
  rw [he,map_add,map_smul,hML,zero_add,smul_eq_mul] at hn
  have ha : 0 < a := lt_of_le_of_ne (nonneg_of_mul_nonneg_right hn ht) (Ne.symm ha_ne)
  let ia : ℤ := ∑ j, integralDualRow (R.basis l.1) l.2 j * (R.basis k.1 k.2) j
  let ib : ℤ := ∑ j, integralDualRow (R.basis k.1) k.2 j * (R.basis l.1 l.2) j
  have hiA : a = (ia : ℝ) := by
    unfold a M b c ia
    rw [realBasis_apply]
    exact integralCoordinate_value (R.basis l.1) l.2 (R.basis k.1 k.2)
  have hiB : L (c l.2) = (ib : ℝ) := by
    unfold L b c ib
    rw [realBasis_apply]
    exact integralCoordinate_value (R.basis k.1) k.2 (R.basis l.1 l.2)
  have hiP : ia * ib = 1 := by
    have h' := (hM (c l.2)).symm
    rw [hc,hiA,hiB,mul_comm] at h'
    exact_mod_cast h'
  have hOne : a = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hiP with h1 | hn1
    · simp [hiA,h1]
    · rw [hiA,hn1,Int.cast_neg,Int.cast_one] at ha
      linarith
  have hv (x : Fin n → ℝ) : actualRowValue R k x = actualRowValue R l x := by
    rw [actualRowValue_eq_neg_repr,actualRowValue_eq_neg_repr,
        ← realCoordinate_apply,← realCoordinate_apply]
    exact congrArg Neg.neg (by simpa only [hOne,mul_one] using (hM x).symm)
  refine ⟨?_,?_⟩
  · funext j
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
    have h' (m : IntegralRowIndex s) :
        actualRowValue R m (Pi.single j (1 : ℝ)) = (actualOutwardRow R m j : ℝ) := by
      unfold actualRowValue
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi,zero_mul]
      · simp
    rw [← h' k,← h' l]
    exact hv _
  · have hmp : k.1.1 ∈ equalityFace (convexHull ℝ s)
        (actualRowValue R l) (actualRowBound R l) := by
      rw [← h]
      exact ⟨k.1.property.1,rfl⟩
    exact (hv k.1.1).trans hmp.2

abbrev Facets (s : Set (Fin n → ℝ)) :=
  {F : Set (Fin n → ℝ) // NonemptyFacet (convexHull ℝ s) F}

/-- Genuine finite once-enumerated primitive nonempty-facet presentation,
derived from the incident-side property of the book's Delzant polytope.
Works as stated also in dimensions zero and one; it does not count the
empty face. -/
theorem actual_delzant_hull_distinct_primitive_facets {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (hne : s.Nonempty) (R : ActualIntegralEdgeData s) :
    ∃ (d : ℕ) (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ),
      let val (i : Fin d) (x : Fin n → ℝ) := ∑ j, x j * (v i j : ℝ)
      let face (i : Fin d) := equalityFace (convexHull ℝ s) (val i) (bounds i)
      {x | ∀ i, val i x ≤ bounds i} = convexHull ℝ s ∧
      Function.Injective face ∧
      (∀ F, F ∈ range face ↔ NonemptyFacet (convexHull ℝ s) F) ∧
      (∀ i (k : ℤ), (∃ u : Fin n → ℤ, v i = k • u) → k = 1 ∨ k = -1) := by
  let rows (k : IntegralRowIndex s) : Facets s :=
    ⟨equalityFace (convexHull ℝ s) (actualRowValue R k) (actualRowBound R k),
     actualRow_isNonemptyFacet hs R k⟩
  have hSur : Function.Surjective rows := by
    rintro ⟨F,hF⟩
    obtain ⟨k,hk⟩ := actualRows_exhaust_nonemptyFacets hs hne R F hF
    exact ⟨k,Subtype.ext hk.symm⟩
  letI : Fintype ((convexHull ℝ s).extremePoints ℝ) :=
    (hs.subset extremePoints_convexHull_subset).fintype
  letI : Finite (Facets s) := Finite.of_surjective rows hSur
  letI : Fintype (Facets s) := Fintype.ofFinite _
  let d := Fintype.card (Facets s)
  let e : Fin d ≃ Facets s := (Fintype.equivFin _).symm
  let rep (i : Fin d) := Classical.choose (hSur (e i))
  have hrep (i : Fin d) : rows (rep i) = e i := Classical.choose_spec (hSur (e i))
  refine ⟨d,fun i ↦ actualOutwardRow R (rep i),fun i ↦ actualRowBound R (rep i),?_,?_,?_,?_⟩
  · rw [← intersection_actualRows_eq_hull hs hne R]
    ext x
    constructor
    · intro hx k
      let j := e.symm (rows k)
      have hj : rows (rep j) = rows k := (hrep j).trans (e.apply_symm_apply _)
      have he := actualRows_eq_of_same_facet hs R (rep j) k (congrArg Subtype.val hj)
      have hh : actualRowValue R (rep j) x ≤ actualRowBound R (rep j) := hx j
      rwa [he.2,show actualRowValue R (rep j) x = actualRowValue R k x from by
        simp only [actualRowValue,he.1]] at hh
    · intro hx i
      exact hx (rep i)
  · intro i j h
    apply e.injective
    rw [← hrep i,← hrep j]
    exact Subtype.ext h
  · intro F
    constructor
    · rintro ⟨j,rfl⟩
      exact (rows (rep j)).property
    · intro hF
      let i := e.symm ⟨F,hF⟩
      exact ⟨i,congrArg Subtype.val ((hrep i).trans (e.apply_symm_apply _))⟩
  · intro i k
    exact negative_integralDualRow_primitive (R.basis (rep i).1) (rep i).2 k

end NativeDelzantVertexCone
