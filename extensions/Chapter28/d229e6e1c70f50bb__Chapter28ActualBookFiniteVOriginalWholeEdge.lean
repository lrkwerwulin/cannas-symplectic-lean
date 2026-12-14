import CannasHarness.Chapter28ActualBookFiniteVExposedRay
import CannasHarness.Chapter28ActualBookNearestSupportExtremeVertex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15300000
noncomputable section

open Set
namespace CannasHarness.Chapter28ActualBookFiniteVOriginalWholeEdge
open CannasHarness.Chapter28ActualBookNearestSupportExtremeVertex
open CannasHarness.Chapter28ActualBookFiniteVOtherHullHeight
open CannasHarness.Chapter28ActualBookPhysicalRadialDirections
open CannasHarness.Chapter28ActualBookFiniteVNormalizedSection
open CannasHarness.Chapter28ActualBookFiniteVExposedRay

variable {n : ℕ}
local notation "R" => (Fin n → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "C" => actualBookPhysicalRadialDirections
local notation "T" => actualBookFiniteVNormalizedSection

private theorem zero_of_nonnegative_read_extreme {Q : Set V} (q : V) (f : V →L[ℝ] ℝ)
    (hF : ∀x∈Q, 0≤f (x-q)) :
    IsExtreme ℝ Q (Q∩{x | f (x-q)=0}) := by
  refine ⟨inter_subset_left,?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨hx,?_⟩
  have he : f (a • x+b • y-q)=0 := hz.2
  have hD : a • x+b • y-q=a • (x-q)+b • (y-q) := calc
    _ = a • x+b • y-(a+b) • q := by rw [hab,one_smul]
    _ = _ := by module
  rw [hD,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hxN := hF x hx
  have hyN := hF y hy
  by_contra ne
  have hPos := mul_pos ha (lt_of_le_of_ne hxN (fun h ↦ ne h.symm))
  linarith only [he,hPos,mul_nonneg hb.le hyN]

/-- A real radial section extreme direction produces an entire
nondegenerate *exposed* segment of the physical original finite-V
carrier. The maximum step is taken in the literal exposed face,
without first constructing or using any finite H representation. -/
theorem actualBookFiniteV_exposedRay_is_wholeSegment (X : Set V) (hX : X.Finite)
    (q : V) (hq : q∈(convexHull ℝ X).extremePoints ℝ)
    (h : V →L[ℝ] ℝ) (hH : ∀ v∈X\{q}, 0<h (v-q))
    (u : V) (hu : u∈(T X q h).extremePoints ℝ) :
    ∃ t : ℝ, 0<t ∧ q≠q+t • u ∧
      ∃ f : V →L[ℝ] ℝ, (∀ x∈convexHull ℝ X, 0≤f (x-q)) ∧
        (convexHull ℝ X ∩ {x | f (x-q)=0}) = segment ℝ q (q+t • u) ∧
        IsExtreme ℝ (convexHull ℝ X) (segment ℝ q (q+t • u)) := by
  let Q := convexHull ℝ X
  have hqQ : q∈Q := extremePoints_subset hq
  have hQU : IsCompact Q := hX.isCompact_convexHull ℝ
  obtain ⟨f,_,hF⟩ := actualBookFiniteVNormalizedSection_extreme_exposes_ray X hX q hq h hH u hu
  let M : Set V := Q∩{x | f (x-q)=0}
  have hMc : IsCompact M :=
    hQU.inter_right (isClosed_eq (f.continuous.comp (continuous_id.sub continuous_const)) continuous_const)
  have hqM : q∈M := ⟨hqQ,by simp⟩
  have huB : u∈T X q h := extremePoints_subset hu
  have huH := actualBookFiniteVNormalizedSection_height X q h hH huB
  obtain ⟨s,hs,hsQ⟩ := actualBookFiniteVNormalizedSection_mem_radial X q hqQ h hH huB
  have hsM : q+s • u∈M := ⟨hsQ,((hF _ hsQ).2).mpr ⟨s,hs.le,rfl⟩⟩
  have hRead (k : ℝ) : h (q+k • u-q)=k := by
    rw [add_sub_cancel_left,map_smul,huH,smul_eq_mul,mul_one]
  have hc : Continuous (fun x : V ↦ h (x-q)) := h.continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨p,hp,hMax⟩ := hMc.exists_isMaxOn ⟨q,hqM⟩ hc.continuousOn
  let t := h (p-q)
  have hMax' (x : V) (hx : x∈M) : h (x-q)≤t := (isMaxOn_iff.mp hMax) x hx
  have ht : 0<t := hs.trans_le ((hRead s) ▸ hMax' _ hsM)
  have hpEq : p=q+t • u := by
    obtain ⟨k,_,hk⟩ := ((hF p hp.1).2).mp hp.2
    have hkT : t=k := by change h (p-q)=k; rw [hk,hRead]
    exact hkT.symm ▸ hk
  have hne : q≠q+t • u := by
    intro he
    have hZero := hRead t
    rw [←he,sub_self,map_zero] at hZero
    exact ht.ne' hZero.symm
  have hSeg : M=segment ℝ q (q+t • u) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,hxray⟩ := ((hF x hx.1).2).mp hx.2
      have hKRead : h (x-q)=k := by rw [hxray,hRead]
      have hK : k≤t := hKRead ▸ hMax' x hx
      rw [segment_eq_image']
      refine ⟨k/t,⟨div_nonneg hk ht.le,(div_le_one ht).mpr hK⟩,?_⟩
      change q+(k/t) • (q+t • u-q)=x
      rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht.ne']
      exact hxray.symm
    · intro hx
      have hxQ := (convex_convexHull ℝ X).segment_subset hqQ (hpEq ▸ hp.1) hx
      rw [segment_eq_image'] at hx
      obtain ⟨r,hr,he⟩ := hx
      refine ⟨hxQ,((hF x hxQ).2).mpr ⟨r*t,mul_nonneg hr.1 ht.le,?_⟩⟩
      simpa only [add_sub_cancel_left,smul_smul] using he.symm
  have hEx := zero_of_nonnegative_read_extreme q f (fun x hx ↦ (hF x hx).1)
  exact ⟨t,ht,hne,f,fun x hx ↦ (hF x hx).1,hSeg,hSeg ▸ hEx⟩

/-- Every strictly positive physical linear test on any true
radial direction is witnessed on a genuine original whole exposed
incident edge. This is the finite-V route, independent of the
separate counted finite-H section proof. -/
theorem exists_actualBookFiniteV_wholeExposedIncidentEdge_positive (X : Set V) (hX : X.Finite)
    (q : V) (hq : q∈(convexHull ℝ X).extremePoints ℝ)
    (ν : R) (d : V) (hd : d∈C (convexHull ℝ X) q) (hTest : 0<d ν) :
    ∃ (u : V) (t : ℝ), 0<t ∧ q≠q+t • u ∧
      IsExtreme ℝ (convexHull ℝ X) (segment ℝ q (q+t • u)) ∧
      0 < (q+t • u-q) ν := by
  obtain ⟨h,hH⟩ := exists_actualBookFiniteV_vertexHeight X hX q hq
  obtain ⟨s,hs,hsQ⟩ := hd
  have hNe : q+s • d≠q := by
    intro he
    have hEval := congrArg (fun x : V ↦ x ν) he
    change q ν+s*d ν=q ν at hEval
    linarith only [hEval,mul_pos hs hTest]
  have hSd := (actualBookFiniteV_actualDisplacement_normalizes X hX q hq h hH hsQ hNe).1
  rw [add_sub_cancel_left,map_smul,smul_eq_mul] at hSd
  have hD : 0<h d := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le hn)) hSd
  let b := (h d)⁻¹ • d
  have hBQ : b∈C (convexHull ℝ X) q := actualBookPhysicalRadial_nonnegative_smul
    (extremePoints_subset hq) ⟨s,hs,hsQ⟩ (inv_nonneg.mpr hD.le)
  have hBH : h b=1 := by
    change h ((h d)⁻¹ • d)=1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hD.ne']
  have hb : b∈T X q h := by
    rw [actualBookFiniteVNormalizedSection_eq_trueSlice X hX q hq h hH]
    exact ⟨hBQ,hBH⟩
  have hBR : 0<b ν := mul_pos (inv_pos.mpr hD) hTest
  obtain ⟨u,hu,hMax⟩ :=
    actualBookCompactRealRead_maximizingVertex (actualBookFiniteVNormalizedSection_compact X hX q h)
      ⟨b,hb⟩ ν
  have hU : 0<u ν := hBR.trans_le (hMax b hb)
  obtain ⟨t,ht,htNe,_,_,_,hSeg⟩ := actualBookFiniteV_exposedRay_is_wholeSegment X hX q hq h hH u hu
  exact ⟨u,t,ht,htNe,hSeg,by rw [add_sub_cancel_left]; exact mul_pos ht hU⟩

#print axioms actualBookFiniteV_exposedRay_is_wholeSegment
#print axioms exists_actualBookFiniteV_wholeExposedIncidentEdge_positive
end CannasHarness.Chapter28ActualBookFiniteVOriginalWholeEdge
