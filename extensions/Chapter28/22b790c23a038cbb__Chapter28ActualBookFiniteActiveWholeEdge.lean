import CannasHarness.Chapter28ActualBookFiniteActiveRayFace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section

open Set
namespace CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookFiniteActiveRadial
open CannasHarness.Chapter28ActualBookFiniteActiveHeight
open CannasHarness.Chapter28ActualBookFiniteActiveCompactSection
open CannasHarness.Chapter28ActualBookFiniteActiveRayFace

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "T" => actualBookFiniteActiveSection
local notation "E" => actualBookFiniteActiveRayFace

theorem actualBookFiniteH_isConvex {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) : Convex ℝ bookQ := by
  rw [A.carrier]
  intro x hx y hy a b ha hb hab f hf
  change a * x (realRow (A.rows f)) + b * y (realRow (A.rows f)) ≤ A.bounds f
  calc
      _ ≤ a*A.bounds f + b*A.bounds f :=
        add_le_add (mul_le_mul_of_nonneg_left (hx f hf) ha) (mul_le_mul_of_nonneg_left (hy f hf) hb)
      _ = _ := by rw [←add_mul,hab,one_mul]

/-- Geometric incidence independent of any list: a whole extreme
face that is a nondegenerate segment and contains the original q. -/
def ActualBookWholeIncidentEdge (bookQ : Set V) (q : V) (edge : Set V) : Prop :=
  IsExtreme ℝ bookQ edge ∧ (∃ a b : V, a ≠ b ∧ edge = segment ℝ a b) ∧ q ∈ edge

/-- Genuine longest allowed step on this ray. Every point of the
actual ray face is in the whole segment, and no farther point of
the original Q belongs to the ray. Its far endpoint is a genuine
vertex of the original Q (not just an extremum of the section). -/
theorem actualBookFiniteActiveExtremeDirection_wholeEdge {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (hQ : IsCompact bookQ)
    (q u : V) (hq : q ∈ bookQ.extremePoints ℝ) (hu : u ∈ (T A q).extremePoints ℝ) :
    ∃ t : ℝ, 0 < t ∧ E A q u = segment ℝ q (q+t • u) ∧
      ActualBookWholeIncidentEdge bookQ q (E A q u) ∧
      q+t • u ∈ bookQ.extremePoints ℝ ∧
      IsGreatest {s : ℝ | 0 ≤ s ∧ q+s • u ∈ bookQ} t := by
  let h := actualBookFiniteActiveHeight A q
  have hqQ : q ∈ bookQ := extremePoints_subset hq
  have huT : u ∈ T A q := extremePoints_subset hu
  have hu1 : h u = 1 := huT.2
  have key (s : ℝ) : h (q+s • u-q) = s := by
    rw [add_sub_cancel_left,map_smul,hu1,smul_eq_mul,mul_one]
  have hqE := (actualBookFiniteActiveRayFace_iff A hqQ huT).mpr
    ⟨hqQ,0,le_rfl,by rw [zero_smul,add_zero]⟩
  obtain ⟨s,hs,hsQ⟩ := (actualBookActiveRadial_iff_positiveStep A q hqQ u).mp huT.1
  have hsE := (actualBookFiniteActiveRayFace_iff A hqQ huT).mpr ⟨hsQ,s,hs.le,rfl⟩
  have hcont : Continuous (fun x : V ↦ h (x-q)) :=
    h.continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨p,hp,hMax⟩ := (actualBookFiniteActiveRayFace_isCompact A q u hQ).exists_isMaxOn
    ⟨q,hqE⟩ hcont.continuousOn
  let t := h (p-q)
  have hMax' (x : V) (hx : x ∈ E A q u) : h (x-q) ≤ t := (isMaxOn_iff.mp hMax) x hx
  have ht : 0 < t := hs.trans_le ((key s) ▸ hMax' _ hsE)
  have hp' : p = q+t • u := calc
    p = q+(p-q) := (add_sub_cancel q p).symm
    _ = q+t • u := congrArg (q+·) hp.2
  have hpQ : p ∈ bookQ := hp.1
  have hqp : q ≠ q+t • u := by
    intro hen
    have hf := key t
    rw [←hen,sub_self,map_zero] at hf
    exact ht.ne' hf.symm
  have hSeg : E A q u = segment ℝ q (q+t • u) := by
    ext x
    constructor
    · intro hx
      rw [segment_eq_image']
      let v := h (x-q)
      have hV : 0 ≤ v := actualBookFiniteActiveHeight_nonneg A q
        (actualBookFiniteActive_displacement A hqQ hx.1)
      refine ⟨v/t,⟨div_nonneg hV ht.le,(div_le_one ht).mpr (hMax' x hx)⟩,?_⟩
      change q+(v/t) • (q+t • u-q) = x
      rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.ne']
      have hRay : x-q = v • u := hx.2
      calc
        q+v • u = q+(x-q) := congrArg (q+·) hRay.symm
        _ = x := add_sub_cancel q x
    · intro hx
      have hxQ : x ∈ bookQ := (actualBookFiniteH_isConvex A).segment_subset hqQ (hp' ▸ hpQ) hx
      rw [segment_eq_image'] at hx
      obtain ⟨v,hv,hv'⟩ := hx
      refine (actualBookFiniteActiveRayFace_iff A hqQ huT).mpr
        ⟨hxQ,v*t,mul_nonneg hv.1 ht.le,?_⟩
      simpa only [add_sub_cancel_left,smul_smul] using hv'.symm
  have hEx := actualBookFiniteActiveRayFace_isExtreme A q u hq hu
  refine ⟨t,ht,hSeg,⟨hEx,⟨q,q+t • u,hqp,hSeg⟩,hqE⟩,?_,?_⟩
  · apply (mem_extremePoints_iff_left).mpr
    refine ⟨hp' ▸ hpQ,?_⟩
    intro x hx y hy hopen
    have hEndE : q+t • u ∈ E A q u := hp' ▸ hp
    have hxE := hEx.left_mem_of_mem_openSegment hx hy hEndE hopen
    have hyE := hEx.right_mem_of_mem_openSegment hx hy hEndE hopen
    obtain ⟨a,b,ha,hb,hab,he⟩ := hopen
    have hEval := congrArg (fun w : V ↦ h (w-q)) he
    have hadd : a • x + b • y - q = a • (x-q) + b • (y-q) := calc
      _ = a • x + b • y - (a+b) • q := by rw [hab,one_smul]
      _ = _ := by module
    change h (a • x + b • y - q) = h (q+t • u-q) at hEval
    rw [hadd,key,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hEval
    have hxLevel : h (x-q) = t := by
      by_contra hne
      have hxa := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hMax' x hxE) hne) ha
      have hyb := mul_le_mul_of_nonneg_left (hMax' y hyE) hb.le
      have hlt : a*h (x-q)+b*h (y-q) < t := calc
        _ < a*t+b*t := add_lt_add_of_lt_of_le hxa hyb
        _ = _ := by rw [←add_mul,hab,one_mul]
      exact hlt.ne hEval
    have hxRay : x-q = h (x-q) • u := hxE.2
    calc
      x = q+(x-q) := (add_sub_cancel q x).symm
      _ = _ := by rw [hxRay,hxLevel]
  · refine ⟨⟨ht.le,hp' ▸ hpQ⟩,?_⟩
    intro v hv
    have hvE := (actualBookFiniteActiveRayFace_iff A hqQ huT).mpr ⟨hv.2,v,hv.1,rfl⟩
    exact (key v) ▸ hMax' _ hvE

#print axioms actualBookFiniteActiveExtremeDirection_wholeEdge
end CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
