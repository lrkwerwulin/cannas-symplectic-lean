import CannasHarness.CodexAIGCChapter28Trapezoid

/-! §28.1 PDF186:b001: the literal rational trapezoid is not Delzant
when the reduced oblique direction has vertical lattice coordinate q > 1. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix BigOperators
open Set
namespace CannasHarness.Delzant.Ch28Trapezoid
local notation "V" => Fin 2 → ℝ

def bottomFace (s w h : ℝ) : Set V := {x ∈ region s w h | x 1 = 0}

theorem bottomFace_eq_segment (s w h : ℝ) (hh : 0 ≤ h) (hw : 0 < w+s*h) :
    bottomFace s w h = segment ℝ (0 : V) (lowerCorner s w h) := by
  ext x
  constructor
  · rintro ⟨⟨hx,_,_,hle⟩,hy⟩
    rw [hy,mul_zero,add_zero] at hle
    refine ⟨1-x 0/(w+s*h),x 0/(w+s*h),sub_nonneg.mpr ((div_le_iff₀ hw).mpr (by simpa using hle)),
      div_nonneg hx hw.le,by ring,?_⟩
    funext i
    fin_cases i
    · change (1-x 0/(w+s*h))*0+(x 0/(w+s*h))*(w+s*h) = x 0
      field_simp
      ring
    · simpa [lowerCorner] using hy.symm
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    have hbw := mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) hw.le
    simp [bottomFace,region,lowerCorner,mul_nonneg hb hw.le,hh,show b*(w+s*h) ≤ w+s*h by simpa using hbw]

theorem bottomFace_isEdge (s w h : ℝ) (hh : 0 ≤ h) (hw : 0 < w+s*h) :
    IsEdge (region s w h) (bottomFace s w h) := by
  refine ⟨?_,⟨fun _ hz => hz.1,?_⟩,?_⟩
  · rw [bottomFace_eq_segment s w h hh hw]
    exact convex_segment _ _
  · intro x hx y hy z hz hseg
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
    refine ⟨hx,?_⟩
    have he : a*x 1+b*y 1=0 := hz.2
    have hax : a*x 1=0 := by
      linarith [mul_nonneg ha.le hx.2.1,mul_nonneg hb.le hy.2.1]
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'
  · rw [bottomFace_eq_segment s w h hh hw,vectorSpan_segment,vsub_eq_sub,sub_zero]
    apply finrank_span_singleton
    intro he
    have h0 := congrFun he 0
    change w+s*h=0 at h0
    exact hw.ne' h0

private theorem endpoint_mem_region (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    lowerCorner s w h ∈ region s w h := by
  change 0 ≤ w+s*h ∧ 0 ≤ (0:ℝ) ∧ 0 ≤ h ∧ w+s*h+s*0 ≤ w+s*h
  exact ⟨add_nonneg hw.le (mul_nonneg hs hh.le),le_rfl,hh.le,by ring_nf; exact le_rfl⟩

theorem lowerCorner_extreme (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    lowerCorner s w h ∈ (region s w h).extremePoints ℝ := by
  have hm := endpoint_mem_region s w h hs hw hh
  have hwidth := add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le)
  refine ⟨hm,?_⟩
  intro x hx y hy hseg
  have hb : lowerCorner s w h ∈ bottomFace s w h := ⟨hm,rfl⟩
  have ho : lowerCorner s w h ∈ obliqueFace s w h := ⟨hm,by change w+s*h+s*0 = _; ring⟩
  have hx0 := (bottomFace_isEdge s w h hh.le hwidth).2.1.left_mem_of_mem_openSegment hx hy hb hseg
  have hx1 := (obliqueFace_isEdge s w h hs hw.le hh).2.1.left_mem_of_mem_openSegment hx hy ho hseg
  have hy0 : x 1 = 0 := hx0.2
  have hx' : x 0+s*x 1=w+s*h := hx1.2
  rw [hy0,mul_zero,add_zero] at hx'
  funext i
  fin_cases i
  · exact hx'
  · exact hy0

theorem not_delzant_rational_trapezoid (p q : ℤ) (hp : 0 ≤ p) (hq : 1 < q)
    (hg : p.gcd q = 1) (w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    ¬ IsDelzant (halfspacePolytope (normals p q) (bounds p q w h)) := by
  have hqp : 0 < q := by omega
  let s : ℝ := p/q
  have hs : 0 ≤ s := div_nonneg (by exact_mod_cast hp) (by exact_mod_cast hqp.le)
  have hqr : (0:ℝ) < q := by exact_mod_cast hqp
  have hwidth := add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le)
  rw [halfspace_eq_region p q hqp]
  change ¬ IsDelzant (region s w h)
  intro hd
  let z := lowerCorner s w h
  have hz := endpoint_mem_region s w h hs hw hh
  obtain ⟨edges,b,hb⟩ := hd.2 z (lowerCorner_extreme s w h hs hw hh)
  let e0 : {e : Set V // IsEdge (region s w h) e ∧ z ∈ e} :=
    ⟨bottomFace s w h,bottomFace_isEdge s w h hh.le hwidth,hz,rfl⟩
  let e1 : {e : Set V // IsEdge (region s w h) e ∧ z ∈ e} :=
    ⟨obliqueFace s w h,obliqueFace_isEdge s w h hs hw.le hh,hz,
      by change w+s*h+s*0 = _; ring⟩
  have hne : edges.symm e0 ≠ edges.symm e1 := by
    intro he
    have he' : bottomFace s w h = obliqueFace s w h :=
      congrArg Subtype.val (edges.symm.injective he)
    have hu : upperCorner w h ∈ obliqueFace s w h := by
      rw [obliqueFace_eq_segment s w h hs hw.le hh]
      exact right_mem_segment ℝ _ _
    rw [← he'] at hu
    exact hh.ne' hu.2
  have h0 : q ∣ b (edges.symm e0) 1 := by
    obtain ⟨x,t,hm,ht,hx⟩ := hb (edges.symm e0)
    rw [edges.apply_symm_apply] at hm
    have hx1 : x 1 = 0 := hm.2
    have he := congrFun hx 1
    change x 1 = 0+t*((b (edges.symm e0) 1 : ℤ):ℝ) at he
    rw [hx1,zero_add,eq_comm,mul_eq_zero] at he
    have ht0 := he.resolve_left ht.ne'
    exact ⟨0,by exact_mod_cast (show ((b (edges.symm e0) 1 : ℤ):ℝ) = (q:ℝ)*0 by simp [ht0])⟩
  have h1 : q ∣ b (edges.symm e1) 1 := by
    obtain ⟨x,t,hm,ht,hx⟩ := hb (edges.symm e1)
    rw [edges.apply_symm_apply] at hm
    let u := b (edges.symm e1)
    have hx0 := congrFun hx 0
    have hx1 := congrFun hx 1
    change x 0 = w+s*h+t*(u 0 : ℝ) at hx0
    change x 1 = 0+t*(u 1 : ℝ) at hx1
    have he : x 0+s*x 1=w+s*h := hm.2
    rw [hx0,hx1] at he
    have hm0 : t*((u 0 : ℝ)+s*(u 1 : ℝ))=0 := by linear_combination he
    have hm1 := (mul_eq_zero.mp hm0).resolve_left ht.ne'
    have hr : (q:ℝ)*(u 0 : ℝ) + (p:ℝ)*(u 1 : ℝ) = 0 := by
      dsimp [s] at hm1
      field_simp at hm1
      linarith
    have hi : q*u 0+p*u 1=0 := by exact_mod_cast hr
    have bez := Int.gcd_eq_gcd_ab p q
    rw [hg] at bez
    refine ⟨u 1*Int.gcdB p q-u 0*Int.gcdA p q,?_⟩
    change u 1 = _
    linear_combination (u 1)*bez + Int.gcdA p q*hi
  have hall (i : Fin 2) : q ∣ b i 1 := by
    have hs' : i = edges.symm e0 ∨ i = edges.symm e1 := by
      revert hne
      generalize edges.symm e0 = a
      generalize edges.symm e1 = c
      fin_cases i <;> fin_cases a <;> fin_cases c <;> decide
    rcases hs' with rfl | rfl
    · exact h0
    · exact h1
  let e : Fin 2 → ℤ := ![0,1]
  have hre := congrFun (b.sum_repr e) 1
  rw [Fin.sum_univ_two] at hre
  change b.repr e 0 * b 0 1 + b.repr e 1 * b 1 1 = 1 at hre
  have hdvd : q ∣ (1 : ℤ) := hre ▸ dvd_add
    (dvd_mul_of_dvd_right (hall 0) _) (dvd_mul_of_dvd_right (hall 1) _)
  have he := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  omega

#print axioms lowerCorner_extreme
#print axioms not_delzant_rational_trapezoid
end CannasHarness.Delzant.Ch28Trapezoid
