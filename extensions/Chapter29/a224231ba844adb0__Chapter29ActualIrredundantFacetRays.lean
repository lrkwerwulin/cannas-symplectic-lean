import CannasHarness.Chapter29FiniteFacetSupportPolar

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29ActualIrredundantFacetRays
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (normal : I→E) (c : I→ℝ) (s : Finset I)
local notation "P" => finiteHalfspacePolytope normal c s

/-- An actual strict point and a genuine irredundancy witness
construct a genuine feasible point where only the selected row is active. -/
theorem actualIrredundantFacet_has_single_active_point (x y:E→L[ℝ]ℝ)
    (hx:∀j∈s,x (normal j)<c j) (i:I) (hi:i∈s) (hy:c i<y (normal i))
    (hOther:∀j∈s,j≠i→y (normal j)≤c j) :
    ∃ q∈P,q (normal i)=c i ∧ ∀j∈s,j≠i→q (normal j)<c j := by
  let a := c i-x (normal i)
  let b := y (normal i)-x (normal i)
  have ha : 0<a := sub_pos.mpr (hx i hi)
  have hb : a<b := by dsimp only [a,b]; linarith
  have hb0 : 0<b := ha.trans hb
  let t := a/b
  have ht : 0<t := div_pos ha hb0
  have ht1 : t<1 := (div_lt_one hb0).mpr hb
  have hta : t*b=a := div_mul_cancel₀ a hb0.ne'
  let q : E→L[ℝ]ℝ := (1-t)•x+t•y
  have hqi : q (normal i)=c i := by
    change (1-t)*x (normal i)+t*y (normal i)=c i
    change t*(y (normal i)-x (normal i))=c i-x (normal i) at hta
    nlinarith
  have hqj (j:I)(hj:j∈s)(hji:j≠i) : q (normal j)<c j := by
    change (1-t)*x (normal j)+t*y (normal j)<c j
    have h₁ := mul_lt_mul_of_pos_left (hx j hj) (sub_pos.mpr ht1)
    have h₂ := mul_le_mul_of_nonneg_left (hOther j hj hji) ht.le
    nlinarith
  refine ⟨q,?_,hqi,hqj⟩
  intro j hj
  by_cases hji : j=i
  · subst j; exact hqi.le
  · exact (hqj j hj hji).le

variable [FiniteDimensional ℝ E]
variable (normal' : J→E) (c' : J→ℝ) (s' : Finset J)
local notation "P'" => finiteHalfspacePolytope normal' c' s'

/-- The exact same finite polytope has a second actual row on this
positive facet ray, and its bound has the same positive scale. This
is derived from feasibility and actual irredundancy, not an assumed
bijection between presentations. -/
theorem actualIrredundantFacet_has_matching_positive_row
    (hP:P=P') (x y:E→L[ℝ]ℝ) (hx:∀j∈s,x (normal j)<c j)
    (i:I) (hi:i∈s) (hy:c i<y (normal i))
    (hOther:∀j∈s,j≠i→y (normal j)≤c j)
    (hNonzero':∀j∈s',normal' j≠0) :
    ∃ j∈s',∃scale:ℝ,0<scale∧normal' j=scale•normal i∧c' j=scale*c i := by
  obtain ⟨q,hq,hqi,hqj⟩ := actualIrredundantFacet_has_single_active_point normal c s x y hx i hi hy hOther
  have hq' : q∈P' := hP ▸ hq
  have hSup (z:E→L[ℝ]ℝ)(hz:z∈P) : z (normal i)≤q (normal i) := hqi.symm ▸ hz i hi
  have hSup' (z:E→L[ℝ]ℝ)(hz:z∈P') : z (normal i)≤q (normal i) := hSup z (hP.symm ▸ hz)
  have hJ : ∃j∈s',q (normal' j)=c' j := by
    by_contra! hn
    have h := (nativeFinite_support_iff_directionPolar normal' c' s' q hq' (normal i)).mp hSup'
    have hD := h (y-x) (fun j hj hj'↦(hn j hj hj').elim)
    change y (normal i)-x (normal i)≤0 at hD
    linarith [hx i hi]
  obtain ⟨j,hj,hqj'⟩ := hJ
  have hjSup (z:E→L[ℝ]ℝ)(hz:z∈P) : z (normal' j)≤q (normal' j) := by
    have hz' : z∈P' := hP ▸ hz
    rw [hqj']
    exact hz' j hj
  have hsp := nativeFinite_support_mem_active_span normal c s q hq (normal' j) hjSup
  have eSet : {n:E | ∃k∈s,q (normal k)=c k∧normal k=n}={normal i} := by
    ext n
    constructor
    · rintro ⟨k,hk,hka,rfl⟩
      have he : k=i := by
        by_contra hkn
        exact (hqj k hk hkn).ne hka
      subst k
      exact mem_singleton _
    · intro hn
      refine ⟨i,hi,hqi,?_⟩
      exact (mem_singleton_iff.mp hn).symm
  rw [eSet] at hsp
  obtain ⟨scale,hscale⟩ := Submodule.mem_span_singleton.mp hsp
  have hscale0 : scale≠0 := by
    intro h
    rw [h,zero_smul] at hscale
    exact hNonzero' j hj hscale.symm
  have hxP : x∈P := fun k hk↦(hx k hk).le
  have hSupx := hjSup x hxP
  rw [←hscale,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hqi] at hSupx
  have hPos : 0<scale := by
    by_contra! hn
    have hneg : scale<0 := lt_of_le_of_ne hn hscale0
    exact (not_lt_of_ge hSupx) (mul_lt_mul_of_neg_left (hx i hi) hneg)
  have hBound : c' j=scale*c i := by
    rw [←hqj',←hscale,map_smul,smul_eq_mul,hqi]
  exact ⟨j,hj,scale,hPos,hscale.symm,hBound⟩

/-- A genuine strict point in one finite presentation remains
strict for all nonzero rows in an equivalent finite presentation. -/
theorem actualEquivalentFiniteFacets_share_strict_points
    (hP:P=P') (x:E→L[ℝ]ℝ) (hx:∀i∈s,x (normal i)<c i)
    (hNonzero':∀j∈s',normal' j≠0) :
    ∀j∈s',x (normal' j)<c' j := by
  have hxP : x∈P := fun i hi↦(hx i hi).le
  have hxP' : x∈P' := hP ▸ hxP
  intro j hj
  refine lt_of_le_of_ne (hxP' j hj) ?_
  intro he
  have hSup (y:E→L[ℝ]ℝ)(hy:y∈P) : y (normal' j)≤x (normal' j) := by
    have hy' : y∈P' := hP ▸ hy
    rw [he]
    exact hy' j hj
  have hsp := nativeFinite_support_mem_active_span normal c s x hxP (normal' j) hSup
  have hempty : {n:E | ∃i∈s,x (normal i)=c i∧normal i=n}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨i,hi,ha,_hn⟩
    exact (hx i hi).ne ha
  rw [hempty,Submodule.span_empty] at hsp
  exact hNonzero' j hj ((Submodule.mem_bot ℝ).mp hsp)

end CannasHarness.Chapter29ActualIrredundantFacetRays
