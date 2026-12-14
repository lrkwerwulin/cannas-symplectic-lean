import CannasHarness.Chapter28ActualBookFiniteVNormalizedSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14700000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookFiniteVExposedRay
open CannasHarness.Chapter28ActualBookFiniteVOtherHullHeight
open CannasHarness.Chapter28ActualBookPhysicalRadialDirections
open CannasHarness.Chapter28ActualBookFiniteVNormalizedSection

variable {n : ℕ}
local notation "V" => ((Fin n → ℝ) →L[ℝ] ℝ)
local notation "N" => actualBookFiniteVNormalize
local notation "T" => actualBookFiniteVNormalizedSection

/-- The normalized true extreme direction is itself a genuine
finite-hull vertex. A second physical nearest-point height exposes
it strictly in the base, not in a closure of a larger cone. -/
theorem actualBookFiniteVNormalizedSection_extreme_strictRead (X : Set V) (hX : X.Finite)
    (q : V) (h : V →L[ℝ] ℝ) (u : V) (hu : u∈(T X q h).extremePoints ℝ) :
    ∃ g : V →L[ℝ] ℝ, ∀ v∈T X q h, v≠u → 0<g (v-u) := by
  let Y := N q h '' (X\{q})
  have hY : Y.Finite := ((hX.sdiff : (X\{q}).Finite).image (N q h))
  obtain ⟨g,hG⟩ := exists_actualBookFiniteV_vertexHeight Y hY u hu
  exact ⟨g,fun v hv hne ↦ (actualBookFiniteV_actualDisplacement_normalizes Y hY u hu g hG hv hne).1⟩

/-- A true section extreme determines an actual *exposed* radial
face: the functional is the second strict read minus the central
height times its value on the chosen direction. This uses no
assumed finite H representation of the original carrier. -/
theorem actualBookFiniteVNormalizedSection_extreme_exposes_ray (X : Set V) (hX : X.Finite)
    (q : V) (hq : q∈(convexHull ℝ X).extremePoints ℝ)
    (h : V →L[ℝ] ℝ) (hH : ∀ v∈X\{q}, 0<h (v-q))
    (u : V) (hu : u∈(T X q h).extremePoints ℝ) :
    ∃ f : V →L[ℝ] ℝ, f u=0 ∧
      ∀ x∈convexHull ℝ X, 0≤f (x-q) ∧
        (f (x-q)=0 ↔ ∃ t : ℝ, 0≤t ∧ x=q+t • u) := by
  obtain ⟨g,hG⟩ := actualBookFiniteVNormalizedSection_extreme_strictRead X hX q h u hu
  let f := g-(g u) • h
  have hU1 : h u=1 := actualBookFiniteVNormalizedSection_height X q h hH (extremePoints_subset hu)
  have hFU : f u=0 := by
    change g u-g u*h u=0
    rw [hU1,mul_one,sub_self]
  refine ⟨f,hFU,fun x hx ↦ ?_⟩
  by_cases hqx : x=q
  · subst x
    rw [sub_self,map_zero]
    exact ⟨le_rfl,⟨fun _ ↦ ⟨0,le_rfl,by rw [zero_smul,add_zero]⟩,fun _ ↦ rfl⟩⟩
  obtain ⟨hp,hBase⟩ := actualBookFiniteV_actualDisplacement_normalizes X hX q hq h hH hx hqx
  let p := h (x-q)
  let b := N q h x
  have hRec : x-q = p • b := by
    change x-q = p • (p⁻¹ • (x-q))
    rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hCalc : f (x-q) = p*g (b-u) := by
    have hGB : g (x-q) = p*g b := by rw [hRec,map_smul,smul_eq_mul]
    change g (x-q)-g u*p = p*g (b-u)
    rw [hGB,map_sub]
    ring
  refine ⟨?_,?_⟩
  · rw [hCalc]
    by_cases hb : b=u
    · rw [hb,sub_self,map_zero,mul_zero]
    · exact (mul_pos hp (hG b hBase hb)).le
  · constructor
    · intro hZero
      have hb : b=u := by
        by_contra hne
        have hPos := mul_pos hp (hG b hBase hne)
        rw [←hCalc,hZero] at hPos
        exact (lt_irrefl _) hPos
      refine ⟨p,hp.le,?_⟩
      calc
        x = q+(x-q) := (add_sub_cancel q x).symm
        _ = q+p • u := by rw [hRec,hb]
    · rintro ⟨t,_,hxt⟩
      rw [hxt,add_sub_cancel_left,map_smul,hFU,smul_zero]

#print axioms actualBookFiniteVNormalizedSection_extreme_strictRead
#print axioms actualBookFiniteVNormalizedSection_extreme_exposes_ray
end CannasHarness.Chapter28ActualBookFiniteVExposedRay
