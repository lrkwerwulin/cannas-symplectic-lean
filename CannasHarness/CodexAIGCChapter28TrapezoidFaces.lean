import CannasHarness.CodexAIGCChapter28TrapezoidNecessity

/-! §28.1 PDF186:b001: actual extreme sets of the drawn trapezoid. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix BigOperators
open Set
namespace CannasHarness.Delzant.Ch28Trapezoid
local notation "V" => Fin 2 → ℝ

private theorem extreme_vertex_pos {ι : Type} [Fintype ι] {A E : Set V}
    (hA : Convex ℝ A) (he : IsExtreme ℝ A E) (v : ι → V) (b : ι → ℝ)
    (hv : ∀ i, v i ∈ A) (hb : ∀ i, 0 ≤ b i) (hbs : ∑ i,b i = 1)
    (hz : (∑ i,b i • v i) ∈ E) {i : ι} (hi : 0 < b i) : v i ∈ E := by
  classical
  let X := ∑ i,b i • v i
  let t := Finset.univ.erase i
  let r := ∑ j ∈ t,b j
  have hrs : r + b i = 1 := by
    rw [show r + b i = ∑ j,b j from Finset.sum_erase_add _ _ (Finset.mem_univ i),hbs]
  have hr : 0 ≤ r := Finset.sum_nonneg (fun j _ => hb j)
  have hxs : (∑ j ∈ t,b j • v j) + b i • v i = X :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  rcases hr.eq_or_lt with hr0 | hrp
  · have hzero : (∑ j ∈ t,b j • v j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hle : b j ≤ r := Finset.single_le_sum (f := b) (fun k _ => hb k) hj
      rw [le_antisymm (hle.trans (le_of_eq hr0.symm)) (hb j),zero_smul]
    have hi1 : b i = 1 := by linarith
    rw [hzero,hi1,one_smul,zero_add] at hxs
    rw [hxs]
    exact hz
  · let y := ∑ j ∈ t,(r⁻¹*b j) • v j
    have hy : y ∈ A := by
      refine hA.sum_mem (fun j _ => mul_nonneg (inv_nonneg.mpr hr) (hb j))
        ?_ (fun j _ => hv j)
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hrp.ne'
    have hry : r • y = ∑ j ∈ t,b j • v j := by
      dsimp [y]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul,← mul_assoc,mul_inv_cancel₀ hrp.ne',one_mul]
    exact he.left_mem_of_mem_openSegment (hv i) hy hz
      ⟨b i,r,hi,hrp,by linarith,hry ▸ (add_comm _ _).trans hxs⟩

theorem extreme_eq_hull_corners (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h)
    (E : Set V) (hc : Convex ℝ E) (he : IsExtreme ℝ (region s w h) E) :
    E = convexHull ℝ (range (trapezoidVertices s w h) ∩ E) := by
  apply subset_antisymm _ (convexHull_min inter_subset_right hc)
  intro x hx
  have hA := he.subset hx
  rw [trapezoid_eq_convexHull_vertices s w h hs hw hh,mem_convexHull_iff_exists_fintype] at hA
  obtain ⟨ι,_,b,v,hb,hbs,hv,rfl⟩ := hA
  let t := Finset.univ.filter (fun i => 0 < b i)
  have ht : ∀ {i : ι}, i ∉ t → b i = 0 := by
    intro i hi
    have hn : ¬ 0 < b i := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
    exact le_antisymm (le_of_not_gt hn) (hb i)
  have hsum := Finset.sum_subset (f := b) (Finset.subset_univ t) (fun i _ hi => ht hi)
  have hvec := Finset.sum_subset (f := fun i => b i • v i) (Finset.subset_univ t)
    (fun i _ hi => by rw [ht hi,zero_smul])
  rw [← hvec]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => hb i) (hsum.trans hbs) ?_
  intro i hi
  apply subset_convexHull ℝ _
  refine ⟨hv i,extreme_vertex_pos (convex_region s w h) he v b ?_ hb hbs hx
    (Finset.mem_filter.mp hi).2⟩
  intro j
  rw [trapezoid_eq_convexHull_vertices s w h hs hw hh]
  exact subset_convexHull ℝ _ (hv j)

def leftFace (s w h : ℝ) : Set V := {x ∈ region s w h | x 0 = 0}
def topFace (s w h : ℝ) : Set V := {x ∈ region s w h | x 1 = h}

theorem leftFace_eq_segment (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    leftFace s w h = segment ℝ (0:V) (leftTop h) := by
  ext x
  constructor
  · rintro ⟨⟨_,hy0,hyh,_⟩,hx⟩
    refine ⟨1-x 1/h,x 1/h,sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by simpa using hyh)),
      div_nonneg hy0 hh.le,by ring,?_⟩
    funext j
    fin_cases j
    · change (1-x 1/h)*0+(x 1/h)*0=x 0
      simp [hx]
    · change (1-x 1/h)*0+(x 1/h)*h=x 1
      field_simp
      ring
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    have hbh : b*h ≤ h := by
      simpa using mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) hh.le
    have hsbh := mul_le_mul_of_nonneg_left hbh hs
    simp [leftFace,region,leftTop,mul_nonneg hb hh.le,hbh,show s*(b*h) ≤ w+s*h by linarith]

theorem topFace_eq_segment (s w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    topFace s w h = segment ℝ (leftTop h) (upperCorner w h) := by
  ext x
  constructor
  · rintro ⟨⟨hx0,_,_,hxw⟩,hy⟩
    rw [hy] at hxw
    have hle : x 0 ≤ w := by linarith
    refine ⟨1-x 0/w,x 0/w,sub_nonneg.mpr ((div_le_iff₀ hw).mpr (by simpa using hle)),
      div_nonneg hx0 hw.le,by ring,?_⟩
    funext j
    fin_cases j
    · change (1-x 0/w)*0+(x 0/w)*w=x 0
      field_simp
      ring
    · change (1-x 0/w)*h+(x 0/w)*h=x 1
      rw [hy]
      ring
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    have he : a*h+b*h=h := by rw [← add_mul,hab,one_mul]
    have hbw : b*w ≤ w := by
      simpa using mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) hw.le
    simp [topFace,region,leftTop,upperCorner,he,hh.le,mul_nonneg hb hw.le,hbw]

private theorem isExtreme_coord (s w h c : ℝ) (i : Fin 2)
    (hbound : ∀ x ∈ region s w h, x i ≤ c) :
    IsExtreme ℝ (region s w h) {x ∈ region s w h | x i = c} := by
  refine ⟨fun _ hx => hx.1,?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
  refine ⟨hx,?_⟩
  have he : a*x i+b*y i=c := hz.2
  have hs : a*(c-x i)+b*(c-y i)=0 := by linear_combination c*hab - he
  have hu : a*(c-x i)=0 := by
    linarith [mul_nonneg ha.le (sub_nonneg.mpr (hbound x hx)),
      mul_nonneg hb.le (sub_nonneg.mpr (hbound y hy))]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left ha.ne')).symm

theorem leftFace_isEdge (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    IsEdge (region s w h) (leftFace s w h) := by
  refine ⟨?_,⟨fun _ hx => hx.1,?_⟩,?_⟩
  · rw [leftFace_eq_segment s w h hs hw hh]
    exact convex_segment _ _
  · intro x hx y hy z hz hseg
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
    have he : a*x 0+b*y 0=0 := hz.2
    have hu : a*x 0=0 := by linarith [mul_nonneg ha.le hx.1,mul_nonneg hb.le hy.1]
    exact ⟨hx,(mul_eq_zero.mp hu).resolve_left ha.ne'⟩
  · rw [leftFace_eq_segment s w h hs hw hh,vectorSpan_segment,vsub_eq_sub,sub_zero]
    apply finrank_span_singleton
    intro he
    have h1 := congrFun he 1
    exact hh.ne' h1

theorem topFace_isEdge (s w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    IsEdge (region s w h) (topFace s w h) := by
  refine ⟨?_,isExtreme_coord s w h h 1 (fun _ hx => hx.2.2.1),?_⟩
  · rw [topFace_eq_segment s w h hw hh]
    exact convex_segment _ _
  · rw [topFace_eq_segment s w h hw hh,vectorSpan_segment,vsub_eq_sub]
    apply finrank_span_singleton
    intro he
    have h0 := congrFun he 0
    change w-0=0 at h0
    linarith

def boundaryFace (s w h : ℝ) : Fin 4 → Set V :=
  ![bottomFace s w h,obliqueFace s w h,topFace s w h,leftFace s w h]

theorem boundaryFace_isEdge (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) (i : Fin 4) :
    IsEdge (region s w h) (boundaryFace s w h i) := by
  fin_cases i
  · exact bottomFace_isEdge s w h hh.le (add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le))
  · exact obliqueFace_isEdge s w h hs hw.le hh
  · exact topFace_isEdge s w h hw hh
  · exact leftFace_isEdge s w h hs hw hh

def firstCorner : Fin 4 → Fin 4 := ![0,1,3,0]
def secondCorner : Fin 4 → Fin 4 := ![1,2,2,3]

theorem boundaryFace_eq_segment (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) (i : Fin 4) :
    boundaryFace s w h i = segment ℝ (trapezoidVertices s w h (firstCorner i))
      (trapezoidVertices s w h (secondCorner i)) := by
  fin_cases i
  · exact bottomFace_eq_segment s w h hh.le (add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le))
  · exact obliqueFace_eq_segment s w h hs hw.le hh
  · exact topFace_eq_segment s w h hw hh
  · exact leftFace_eq_segment s w h hs hw hh

private theorem corner_mem (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) (i : Fin 4) :
    trapezoidVertices s w h i ∈ region s w h := by
  rw [trapezoid_eq_convexHull_vertices s w h hs hw hh]
  exact subset_convexHull ℝ _ (mem_range_self i)

theorem corner_mem_boundary_iff (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h)
    (k i : Fin 4) : trapezoidVertices s w h k ∈ boundaryFace s w h i ↔
    k = firstCorner i ∨ k = secondCorner i := by
  have hW := add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le)
  fin_cases k <;> fin_cases i
  all_goals change (_ ∧ _) ↔ _
  all_goals rw [and_iff_right (corner_mem s w h hs hw hh _)]
  all_goals simp [firstCorner,secondCorner,trapezoidVertices,lowerCorner,upperCorner,leftTop,
    hw.ne',hh.ne',hW.ne']
  all_goals linarith

theorem boundaryFace_injective (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    Function.Injective (boundaryFace s w h) := by
  intro i j hij
  have h0 := Set.ext_iff.mp hij (trapezoidVertices s w h 0)
  have h1 := Set.ext_iff.mp hij (trapezoidVertices s w h 1)
  have h2 := Set.ext_iff.mp hij (trapezoidVertices s w h 2)
  have h3 := Set.ext_iff.mp hij (trapezoidVertices s w h 3)
  simp only [corner_mem_boundary_iff s w h hs hw hh] at h0 h1 h2 h3
  fin_cases i <;> fin_cases j
  all_goals simp [firstCorner,secondCorner] at h0 h1 h2 h3 ⊢

private theorem span_corners_eq_top {E : Set V} (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w)
    (hh : 0 < h) (h0 : (0:V) ∈ E) (h1 : lowerCorner s w h ∈ E)
    (h3 : leftTop h ∈ E) : vectorSpan ℝ E = ⊤ := by
  apply top_unique
  intro x _
  have hW := add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le)
  have ha : lowerCorner s w h ∈ vectorSpan ℝ E := by
    have ha := vsub_mem_vectorSpan ℝ h1 h0
    rwa [vsub_eq_sub,sub_zero] at ha
  have hb : leftTop h ∈ vectorSpan ℝ E := by
    have hb := vsub_mem_vectorSpan ℝ h3 h0
    rwa [vsub_eq_sub,sub_zero] at hb
  have he : x = (x 0/(w+s*h)) • lowerCorner s w h + (x 1/h) • leftTop h := by
    funext i
    fin_cases i
    · change x 0 = x 0/(w+s*h)*(w+s*h)+x 1/h*0
      field_simp
      ring
    · change x 1 = x 0/(w+s*h)*0+x 1/h*h
      field_simp
      ring
  rw [he]
  exact (vectorSpan ℝ E).add_mem ((vectorSpan ℝ E).smul_mem _ ha) ((vectorSpan ℝ E).smul_mem _ hb)

private theorem diagonal_crossing (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    ∃ x, x ∈ openSegment ℝ (0:V) (upperCorner w h) ∧
      x ∈ openSegment ℝ (lowerCorner s w h) (leftTop h) := by
  let W := w+s*h
  have hW : 0 < W := add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le)
  let d := W+w
  have hd : 0 < d := add_pos hW hw
  let a := w/d
  let b := W/d
  have hab : a+b=1 := by dsimp [a,b]; field_simp; dsimp [d]; ring
  have ha : 0 < a := div_pos hw hd
  have hb : 0 < b := div_pos hW hd
  refine ⟨a • (0:V)+b • upperCorner w h,⟨a,b,ha,hb,hab,rfl⟩,⟨a,b,ha,hb,hab,?_⟩⟩
  funext i
  fin_cases i
  · change a*(w+s*h)+b*0 = a*0+b*w
    dsimp [a,b,W]
    field_simp
    ring
  · change a*0+b*h = a*0+b*h
    rfl

private theorem no_opposite_corners {E : Set V} (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h)
    (hc : Convex ℝ E) (he : IsExtreme ℝ (region s w h) E)
    (hd : Module.finrank ℝ (vectorSpan ℝ E) = 1) :
    ¬ ((0:V) ∈ E ∧ upperCorner w h ∈ E) ∧ ¬ (lowerCorner s w h ∈ E ∧ leftTop h ∈ E) := by
  obtain ⟨x,hxa,hxb⟩ := diagonal_crossing s w h hs hw hh
  have hm0 : (0:V) ∈ region s w h := corner_mem s w h hs hw hh 0
  have hm1 : lowerCorner s w h ∈ region s w h := corner_mem s w h hs hw hh 1
  have hm2 : upperCorner w h ∈ region s w h := corner_mem s w h hs hw hh 2
  have hm3 : leftTop h ∈ region s w h := corner_mem s w h hs hw hh 3
  have hn (h0 : (0:V) ∈ E) (h1 : lowerCorner s w h ∈ E) (h3 : leftTop h ∈ E) : False := by
    rw [span_corners_eq_top s w h hs hw hh h0 h1 h3,finrank_top,Module.finrank_fintype_fun_eq_card] at hd
    simp at hd
  constructor
  · rintro ⟨h0,h2⟩
    have hx := hc.openSegment_subset h0 h2 hxa
    exact hn h0 (he.left_mem_of_mem_openSegment hm1 hm3 hx hxb)
      (he.right_mem_of_mem_openSegment hm1 hm3 hx hxb)
  · rintro ⟨h1,h3⟩
    have hx := hc.openSegment_subset h1 h3 hxb
    exact hn (he.left_mem_of_mem_openSegment hm0 hm2 hx hxa) h1 h3

set_option maxHeartbeats 1200000 in
theorem isEdge_iff_boundaryFace (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h)
    (E : Set V) : IsEdge (region s w h) E ↔ E ∈ range (boundaryFace s w h) := by
  constructor
  · rintro ⟨hc,he,hd⟩
    have hn := no_opposite_corners s w h hs hw hh hc he hd
    have hnot01 (i : Fin 4) : ¬ ∀ j, trapezoidVertices s w h j ∈ E → j = i := by
      intro hv
      have hsub : range (trapezoidVertices s w h) ∩ E ⊆ {trapezoidVertices s w h i} := by
        rintro _ ⟨⟨j,rfl⟩,hj⟩
        rw [hv j hj]
        exact mem_singleton _
      have hh' : E ⊆ {trapezoidVertices s w h i} :=
        (extreme_eq_hull_corners s w h hs hw hh E hc he).subset.trans
          (convexHull_min hsub (convex_singleton _))
      have hvs := vectorSpan_mono ℝ hh'
      rw [vectorSpan_singleton] at hvs
      rw [le_bot_iff.mp hvs] at hd
      simp at hd
    have hex : ∃ f : Fin 4, ∀ i : Fin 4,
        trapezoidVertices s w h i ∈ E ↔ i = firstCorner f ∨ i = secondCorner f := by
      have h0 := hnot01 0
      have h1 := hnot01 1
      have h2 := hnot01 2
      have h3 := hnot01 3
      simp [Fin.forall_fin_succ,Fin.exists_fin_succ,firstCorner,secondCorner,trapezoidVertices]
        at h0 h1 h2 h3 ⊢
      tauto
    obtain ⟨f,hf⟩ := hex
    have heq : range (trapezoidVertices s w h) ∩ E =
        range (trapezoidVertices s w h) ∩ boundaryFace s w h f := by
      ext x
      by_cases hx : x ∈ range (trapezoidVertices s w h)
      · obtain ⟨i,rfl⟩ := hx
        simp only [mem_inter_iff,mem_range_self,true_and,hf,corner_mem_boundary_iff s w h hs hw hh]
      · simp [hx]
    have hF := boundaryFace_isEdge s w h hs hw hh f
    refine ⟨f,?_⟩
    calc
      boundaryFace s w h f = convexHull ℝ (range (trapezoidVertices s w h) ∩ boundaryFace s w h f) :=
        extreme_eq_hull_corners s w h hs hw hh _ hF.1 hF.2.1
      _ = convexHull ℝ (range (trapezoidVertices s w h) ∩ E) := by rw [← heq]
      _ = E := (extreme_eq_hull_corners s w h hs hw hh E hc he).symm
  · rintro ⟨i,rfl⟩
    exact boundaryFace_isEdge s w h hs hw hh i

theorem extremePoints_eq_trapezoidVertices (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    (region s w h).extremePoints ℝ = range (trapezoidVertices s w h) := by
  apply subset_antisymm
  · rw [trapezoid_eq_convexHull_vertices s w h hs hw hh]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨i,rfl⟩
    refine ⟨corner_mem s w h hs hw hh i,?_⟩
    intro x hx y hy hxy
    have get (f : Fin 4) (hm : i = firstCorner f ∨ i = secondCorner f) :
        x ∈ boundaryFace s w h f := (boundaryFace_isEdge s w h hs hw hh f).2.1.left_mem_of_mem_openSegment hx hy
          ((corner_mem_boundary_iff s w h hs hw hh i f).mpr hm) hxy
    fin_cases i
    · have h0 : x 0 = 0 := (get 3 (Or.inl rfl)).2
      have h1 : x 1 = 0 := (get 0 (Or.inl rfl)).2
      funext j
      fin_cases j
      · exact h0
      · exact h1
    · have h0 : x 0+s*x 1 = w+s*h := (get 1 (Or.inl rfl)).2
      have h1 : x 1 = 0 := (get 0 (Or.inr rfl)).2
      rw [h1,mul_zero,add_zero] at h0
      funext j
      fin_cases j
      · exact h0
      · exact h1
    · have h0 : x 0+s*x 1 = w+s*h := (get 1 (Or.inr rfl)).2
      have h1 : x 1 = h := (get 2 (Or.inr rfl)).2
      funext j
      fin_cases j
      · change x 0 = w
        rw [h1] at h0
        linarith
      · exact h1
    · have h0 : x 0 = 0 := (get 3 (Or.inr rfl)).2
      have h1 : x 1 = h := (get 2 (Or.inl rfl)).2
      funext j
      fin_cases j
      · exact h0
      · exact h1

#print axioms boundaryFace_injective
#print axioms isEdge_iff_boundaryFace
#print axioms extremePoints_eq_trapezoidVertices
#print axioms extreme_eq_hull_corners
#print axioms leftFace_isEdge
#print axioms topFace_isEdge
end CannasHarness.Delzant.Ch28Trapezoid
