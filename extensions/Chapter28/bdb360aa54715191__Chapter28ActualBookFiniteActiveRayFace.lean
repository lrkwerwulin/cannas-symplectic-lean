import CannasHarness.Chapter28ActualBookFiniteActiveCompactSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13500000
noncomputable section

open Set
namespace CannasHarness.Chapter28ActualBookFiniteActiveRayFace
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookFiniteActiveRadial
open CannasHarness.Chapter28ActualBookFiniteActiveHeight
open CannasHarness.Chapter28ActualBookFiniteActiveCompactSection

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "C" => actualBookActiveDirectionCone
local notation "H" => actualBookFiniteActiveHeight
local notation "T" => actualBookFiniteActiveSection

/-- The portion of a normalized ray in the literal original Q.
The active height gives its unique nonnegative scalar coordinate. -/
def actualBookFiniteActiveRayFace {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q u : V) : Set V :=
  bookQ ∩ {x | x-q = H A q (x-q) • u}

local notation "E" => actualBookFiniteActiveRayFace

theorem actualBookFiniteActive_displacement {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) {q x : V}
    (hq : q ∈ bookQ) (hx : x ∈ bookQ) : x-q ∈ C A q := by
  apply (actualBookActiveRadial_iff_positiveStep A q hq (x-q)).mpr
  exact ⟨1,one_pos,by simpa only [one_smul,add_sub_cancel] using hx⟩

theorem actualBookFiniteActiveRayFace_iff {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) {q u x : V}
    (hq : q ∈ bookQ) (hu : u ∈ T A q) :
    x ∈ E A q u ↔ x ∈ bookQ ∧ ∃ t : ℝ, 0 ≤ t ∧ x = q+t • u := by
  constructor
  · intro h
    refine ⟨h.1,H A q (x-q),actualBookFiniteActiveHeight_nonneg A q
      (actualBookFiniteActive_displacement A hq h.1),?_⟩
    calc
      x = q+(x-q) := (add_sub_cancel q x).symm
      _ = q+H A q (x-q) • u := congrArg (q+·) h.2
  · rintro ⟨hx,t,_,rfl⟩
    refine ⟨hx,?_⟩
    change q+t • u-q = H A q (q+t • u-q) • u
    rw [add_sub_cancel_left,map_smul,hu.2,smul_eq_mul,mul_one]

/-- The true intersection of Q with the ray of a height-one
extreme direction is an extreme face of the same original Q.
Both zero-height endpoint degeneracies are included. -/
theorem actualBookFiniteActiveRayFace_isExtreme {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q u : V)
    (hq : q ∈ bookQ.extremePoints ℝ) (hu : u ∈ (T A q).extremePoints ℝ) :
    IsExtreme ℝ bookQ (E A q u) := by
  refine ⟨inter_subset_left,?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,hab,he⟩
  let X := x-q
  let Y := y-q
  let Z := z-q
  let h := H A q
  have hqQ : q ∈ bookQ := extremePoints_subset hq
  have hX : X ∈ C A q := actualBookFiniteActive_displacement A hqQ hx
  have hY : Y ∈ C A q := actualBookFiniteActive_displacement A hqQ hy
  have hEq : a • X + b • Y = Z := calc
    _ = a • x + b • y - (a+b) • q := by dsimp [X,Y]; module
    _ = Z := by rw [he,hab,one_smul]
  have hLevel : h Z = a*h X + b*h Y := by
    rw [←hEq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hRay : Z = h Z • u := hz.2
  refine ⟨hx,?_⟩
  change X = h X • u
  by_cases hx0 : X = 0
  · rw [hx0,map_zero,zero_smul]
  by_cases hy0 : Y = 0
  · have he1 : a • X = Z := by simpa only [hy0,smul_zero,add_zero] using hEq
    have he2 : h Z = a*h X := by simpa only [hy0,map_zero,mul_zero,add_zero] using hLevel
    exact (smul_right_inj ha.ne').mp (by rw [smul_smul,←he2]; exact he1.trans hRay)
  have hpX : 0 < h X := actualBookFiniteActiveHeight_pos A q hq hX hx0
  have hpY : 0 < h Y := actualBookFiniteActiveHeight_pos A q hq hY hy0
  have hpZ : 0 < h Z := hLevel ▸ add_pos (mul_pos ha hpX) (mul_pos hb hpY)
  obtain ⟨hTX,hNX⟩ := actualBookFiniteActiveSection_normalize A q hq hX hx0
  have hTY := (actualBookFiniteActiveSection_normalize A q hq hY hy0).1
  have hNorm : u ∈ openSegment ℝ ((h X)⁻¹ • X) ((h Y)⁻¹ • Y) := by
    let c := a*h X/h Z
    let d := b*h Y/h Z
    refine ⟨c,d,div_pos (mul_pos ha hpX) hpZ,div_pos (mul_pos hb hpY) hpZ,?_,?_⟩
    · dsimp [c,d]
      rw [←add_div,←hLevel,div_self hpZ.ne']
    · have hc : h Z * (c * (h X)⁻¹) = a := by
        dsimp [c]
        field_simp [hpX.ne',hpZ.ne']
      have hd : h Z * (d * (h Y)⁻¹) = b := by
        dsimp [d]
        field_simp [hpY.ne',hpZ.ne']
      apply (smul_right_inj hpZ.ne').mp
      simp only [smul_add,smul_smul,hc,hd]
      exact hEq.trans hRay
  exact hNX.trans (congrArg (fun v : V ↦ h X • v) (hu.2 hTX hTY hNorm))

/-- The ray equation is closed; the actual Q may be unbounded. -/
theorem actualBookFiniteActiveRayFace_isCompact {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q u : V)
    (hQ : IsCompact bookQ) : IsCompact (E A q u) := by
  apply hQ.inter_right
  apply isClosed_eq (continuous_id.sub continuous_const)
  exact ((H A q).continuous.comp (continuous_id.sub continuous_const)).smul continuous_const

#print axioms actualBookFiniteActiveRayFace_iff
#print axioms actualBookFiniteActiveRayFace_isExtreme
#print axioms actualBookFiniteActiveRayFace_isCompact
end CannasHarness.Chapter28ActualBookFiniteActiveRayFace
