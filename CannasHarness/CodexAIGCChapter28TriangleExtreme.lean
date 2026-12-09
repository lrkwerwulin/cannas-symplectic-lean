import CannasHarness.CodexAIGCChapter28TriangleBases

/-! §28.1 PDF187:b002: native convex extreme sets of the unit triangle. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators Matrix
open Set
namespace CannasHarness.Delzant.Ch28UnitTriangle
local notation "V" => Fin 2 → ℝ
local notation "T" => halfspacePolytope normals bounds

private theorem vertex_mem_triangle (i : Fin 3) : vertex i ∈ T := by
  rw [halfspace_eq_convexHull_vertices]
  exact subset_convexHull ℝ _ (mem_range_self i)

private theorem nonnegative_bary (x : V) (hx : x ∈ T) (i : Fin 3) : 0 ≤ bary x i := by
  rw [halfspace_eq_triangle] at hx
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 at hx
  fin_cases i
  · change 0 ≤ 1-x 0-x 1; linarith [hx.2.2]
  · exact hx.1
  · exact hx.2.1

private theorem sum_bary (x : V) : (∑ i, bary x i) = 1 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  change (1-x 0-x 1)+(x 0+x 1) = 1
  ring

private theorem reconstruct_bary (x : V) : (∑ i, bary x i • vertex i) = x := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  funext j
  fin_cases j
  · change (1-x 0-x 1)*0 + (x 0*1+x 1*0) = x 0; ring
  · change (1-x 0-x 1)*0 + (x 0*0+x 1*1) = x 1; ring

theorem vertex_mem_extreme_of_bary_pos {E : Set V} (hE : IsExtreme ℝ T E)
    {x : V} (hx : x ∈ E) {i : Fin 3} (hi : 0 < bary x i) : vertex i ∈ E := by
  let s := Finset.univ.erase i
  let r := ∑ j ∈ s, bary x j
  have hrs : r + bary x i = 1 := by
    rw [show r + bary x i = ∑ j, bary x j from
      Finset.sum_erase_add _ _ (Finset.mem_univ i),sum_bary]
  have hr : 0 ≤ r := Finset.sum_nonneg (fun j _ => nonnegative_bary x (hE.subset hx) j)
  have hxs : (∑ j ∈ s, bary x j • vertex j) + bary x i • vertex i = x := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i),reconstruct_bary]
  rcases hr.eq_or_lt with hr0 | hrp
  · have hz : ∀ j ∈ s, bary x j = 0 := by
      intro j hj
      have hle := Finset.single_le_sum
        (f := bary x) (fun k _ => nonnegative_bary x (hE.subset hx) k) hj
      change bary x j ≤ r at hle
      exact le_antisymm (hle.trans (le_of_eq hr0.symm)) (nonnegative_bary x (hE.subset hx) j)
    have hzero : (∑ j ∈ s, bary x j • vertex j) = 0 := Finset.sum_eq_zero
      (fun j hj => by rw [hz j hj,zero_smul])
    have hi1 : bary x i = 1 := by linarith
    rw [hzero,hi1,one_smul,zero_add] at hxs
    rwa [hxs]
  · let y := ∑ j ∈ s, (r⁻¹ * bary x j) • vertex j
    have hy : y ∈ T := by
      rw [halfspace_eq_convexHull_vertices]
      refine (convex_convexHull ℝ _).sum_mem
        (fun j _ => mul_nonneg (inv_nonneg.mpr hr) (nonnegative_bary x (hE.subset hx) j))
        ?_ (fun j _ => subset_convexHull ℝ _ (mem_range_self j))
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hrp.ne'
    have hry : r • y = ∑ j ∈ s, bary x j • vertex j := by
      dsimp [y]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul,← mul_assoc,mul_inv_cancel₀ hrp.ne',one_mul]
    apply hE.left_mem_of_mem_openSegment (vertex_mem_triangle i) hy hx
    exact ⟨bary x i,r,hi,hrp,by linarith,hry ▸ (add_comm _ _).trans hxs⟩

theorem convex_extreme_eq_convexHull_vertices {E : Set V} (hEc : Convex ℝ E)
    (hE : IsExtreme ℝ T E) : E = convexHull ℝ (range vertex ∩ E) := by
  apply subset_antisymm _ (convexHull_min inter_subset_right hEc)
  intro x hx
  let s := Finset.univ.filter (fun i => 0 < bary x i)
  have hs : ∀ {i : Fin 3}, i ∉ s → bary x i = 0 := by
    intro i hi
    have hnp : ¬ 0 < bary x i := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    exact le_antisymm (le_of_not_gt hnp) (nonnegative_bary x (hE.subset hx) i)
  have hsum := Finset.sum_subset (f := bary x) (Finset.subset_univ s)
    (fun i _ hi => hs hi)
  have hv := Finset.sum_subset (f := fun i => bary x i • vertex i) (Finset.subset_univ s)
    (fun i _ hi => by rw [hs hi,zero_smul])
  rw [sum_bary] at hsum
  rw [reconstruct_bary] at hv
  rw [← hv]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => nonnegative_bary x (hE.subset hx) i) hsum ?_
  intro i hi
  exact subset_convexHull ℝ _ ⟨mem_range_self i,
    vertex_mem_extreme_of_bary_pos hE hx (Finset.mem_filter.mp hi).2⟩

private theorem convex_T : Convex ℝ T := by
  rw [halfspace_eq_convexHull_vertices]
  exact convex_convexHull ℝ _

private theorem convex_supportingFace (f : Fin 3) : Convex ℝ (supportingFace f) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_T hx.1 hy.1 ha hb hab,?_⟩
  have he : dualProjection normals (a • x + b • y) f =
      a * dualProjection normals x f + b * dualProjection normals y f := by
    simp only [dualProjection,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,hx.2,hy.2,← add_mul,hab,one_mul]

def firstFaceVertex : Fin 3 → Fin 3 := ![0,0,1]
def secondFaceVertex : Fin 3 → Fin 3 := ![2,1,2]

private theorem active_face_vertices (i f : Fin 3) :
    vertex i ∈ supportingFace f ↔ i = firstFaceVertex f ∨ i = secondFaceVertex f := by
  rw [vertex_mem_supportingFace]
  fin_cases i <;> fin_cases f <;> simp [incidentNormals,firstFaceVertex,secondFaceVertex]

theorem supportingFace_eq_segment (f : Fin 3) :
    supportingFace f = segment ℝ (vertex (firstFaceVertex f)) (vertex (secondFaceVertex f)) := by
  rw [convex_extreme_eq_convexHull_vertices (convex_supportingFace f) (supportingFace_isExtreme f),
    ← convexHull_pair]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    rw [active_face_vertices] at hi
    rcases hi with rfl | rfl <;> simp
  · intro hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨mem_range_self _,(active_face_vertices _ _).mpr (Or.inl rfl)⟩
    · exact ⟨mem_range_self _,(active_face_vertices _ _).mpr (Or.inr rfl)⟩

private theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j
  all_goals norm_num [vertex] at h0
  all_goals norm_num [vertex] at h1
  all_goals rfl

theorem supportingFace_isFacet (f : Fin 3) : IsFacet T (supportingFace f) := by
  refine ⟨convex_supportingFace f,supportingFace_isExtreme f,?_⟩
  rw [supportingFace_eq_segment,vectorSpan_segment,vsub_eq_sub]
  have h : firstFaceVertex f ≠ secondFaceVertex f := by
    fin_cases f <;> decide
  rw [finrank_span_singleton (sub_ne_zero.mpr (fun he => h (vertex_injective he.symm)))]

private theorem span_of_three_eq_top {E : Set V} (h0 : vertex 0 ∈ E) (h1 : vertex 1 ∈ E)
    (h2 : vertex 2 ∈ E) : vectorSpan ℝ E = ⊤ := by
  apply top_unique
  intro x _
  have ha : vertex 1 ∈ vectorSpan ℝ E := by
    have hh := vsub_mem_vectorSpan ℝ h1 h0
    rwa [vsub_eq_sub, show vertex 0 = 0 by funext j; fin_cases j <;> rfl,sub_zero] at hh
  have hb : vertex 2 ∈ vectorSpan ℝ E := by
    have hh := vsub_mem_vectorSpan ℝ h2 h0
    rwa [vsub_eq_sub, show vertex 0 = 0 by funext j; fin_cases j <;> rfl,sub_zero] at hh
  have he : x = x 0 • vertex 1 + x 1 • vertex 2 := by
    funext i
    fin_cases i
    · change x 0 = x 0*1+x 1*0; ring
    · change x 1 = x 0*0+x 1*1; ring
  rw [he]
  exact (vectorSpan ℝ E).add_mem ((vectorSpan ℝ E).smul_mem _ ha) ((vectorSpan ℝ E).smul_mem _ hb)

private theorem intersection_vertices_cases {E : Set V} (h : Module.finrank ℝ (vectorSpan ℝ E) = 1)
    (hc : Convex ℝ E) (he : IsExtreme ℝ T E) :
    ∃ f : Fin 3, range vertex ∩ E = range vertex ∩ supportingFace f := by
  classical
  have hnot3 : ¬ (vertex 0 ∈ E ∧ vertex 1 ∈ E ∧ vertex 2 ∈ E) := by
    rintro ⟨h0,h1,h2⟩
    rw [span_of_three_eq_top h0 h1 h2,finrank_top,Module.finrank_fintype_fun_eq_card] at h
    simp at h
  have hnot01 (i : Fin 3) : ¬ (∀ j, vertex j ∈ E → j = i) := by
    intro hv
    have hs : range vertex ∩ E ⊆ {vertex i} := by
      rintro _ ⟨⟨j,rfl⟩,hj⟩
      rw [hv j hj]
      exact mem_singleton _
    have hh : E ⊆ {vertex i} := by
      rw [convex_extreme_eq_convexHull_vertices hc he]
      exact convexHull_min hs (convex_singleton _)
    have hvs := vectorSpan_mono ℝ hh
    rw [vectorSpan_singleton] at hvs
    rw [le_bot_iff.mp hvs] at h
    simp at h
  have hex : ∃ f : Fin 3, ∀ i : Fin 3,
      vertex i ∈ E ↔ i = firstFaceVertex f ∨ i = secondFaceVertex f := by
    have h0 := hnot01 0
    have h1 := hnot01 1
    have h2 := hnot01 2
    simp [Fin.forall_fin_succ,Fin.exists_fin_succ,firstFaceVertex,secondFaceVertex] at h0 h1 h2 ⊢
    tauto
  obtain ⟨f,hf⟩ := hex
  refine ⟨f,?_⟩
  ext x
  by_cases hx : x ∈ range vertex
  · obtain ⟨i,rfl⟩ := hx
    simp only [mem_inter_iff,mem_range_self,true_and,hf,active_face_vertices]
  · simp [hx]

theorem isFacet_iff_supportingFace (E : Set V) :
    IsFacet T E ↔ E ∈ range supportingFace := by
  constructor
  · rintro ⟨hc,he,hd⟩
    have h : Module.finrank ℝ (vectorSpan ℝ E) = 1 := by omega
    obtain ⟨f,hf⟩ := intersection_vertices_cases h hc he
    refine ⟨f,?_⟩
    calc
      supportingFace f = convexHull ℝ (range vertex ∩ supportingFace f) :=
        convex_extreme_eq_convexHull_vertices (convex_supportingFace f) (supportingFace_isExtreme f)
      _ = convexHull ℝ (range vertex ∩ E) := by rw [← hf]
      _ = E := (convex_extreme_eq_convexHull_vertices hc he).symm
  · rintro ⟨f,rfl⟩
    exact supportingFace_isFacet f

theorem unitTriangle_isFacetPresentation : IsFacetPresentation normals bounds := by
  exact ⟨supportingFace_injective,fun E => (isFacet_iff_supportingFace E).symm,
    fun i k ⟨u,h⟩ => normals_primitive i k u h⟩

#print axioms unitTriangle_isFacetPresentation
#print axioms supportingFace_eq_segment
#print axioms convex_extreme_eq_convexHull_vertices
end CannasHarness.Delzant.Ch28UnitTriangle
