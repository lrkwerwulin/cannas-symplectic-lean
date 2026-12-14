import CannasHarness.Chapter29LiteralBookSpherePhaseClock

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology Complex ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock

/-- Level of the actual physical moment, with its original subspace topology. -/
abbrev BookPhysicalLatitude (h : ℝ) := {p : BookRoundSphere // bookSphereHeight p = h}

def interiorToBookHeight (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) : BookHeight :=
  ⟨h,⟨hh.1.le,hh.2.le⟩⟩

def bookPhysicalLatitudeRadius (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) : ℝ :=
  bookLatitudeRadius (interiorToBookHeight h hh)

theorem bookPhysicalLatitudeRadius_pos (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    0 < bookPhysicalLatitudeRadius h hh := by
  have hn := bookLatitudeRadius_nonneg (interiorToBookHeight h hh)
  have hz : bookLatitudeRadius (interiorToBookHeight h hh) ≠ 0 := by
    intro h0
    rcases (bookLatitudeRadius_eq_zero_iff (interiorToBookHeight h hh)).mp h0 with e|e
    · change h = -1 at e
      linarith [hh.1]
    · change h = 1 at e
      linarith [hh.2]
  exact lt_of_le_of_ne hn (Ne.symm hz)

def bookPhysicalLatitudeMap {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (u : BookUnitPhase) :
    BookPhysicalLatitude h :=
  ⟨bookCylinderLatitude (u,interiorToBookHeight h hh),rfl⟩

theorem bookPhysicalLatitudeMap_horizontal {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (u : BookUnitPhase) :
    bookSphereHorizontal (bookPhysicalLatitudeMap hh u).val =
      (bookPhysicalLatitudeRadius h hh : ℂ)*u.val :=
  bookCylinderLatitude_horizontal _

theorem bookPhysicalLatitude_horizontal_norm {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (p : BookPhysicalLatitude h) :
    ‖bookSphereHorizontal p.val‖ = bookPhysicalLatitudeRadius h hh := by
  have hsq : ‖bookSphereHorizontal p.val‖ ^ 2 = bookPhysicalLatitudeRadius h hh ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq,bookPhysicalLatitudeRadius,bookLatitudeRadius_sq]
    change Complex.normSq (bookSphereHorizontal p.val) = 1 - h^2
    have hp := bookSphere_coordinates_energy p.val
    rw [p.property] at hp
    linarith
  have ha := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rwa [abs_of_nonneg (norm_nonneg _),abs_of_pos (bookPhysicalLatitudeRadius_pos h hh)] at ha

/-- Read out the genuine geometric phase, rather than choose an angle representative. -/
def bookPhysicalLatitudePhase {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (p : BookPhysicalLatitude h) :
    BookUnitPhase :=
  bookPhasePoint (bookSphereHorizontal p.val / (bookPhysicalLatitudeRadius h hh : ℂ)) (by
    have hr := bookPhysicalLatitudeRadius_pos h hh
    rw [norm_div,bookPhysicalLatitude_horizontal_norm hh p,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,div_self hr.ne'])

theorem bookPhysicalLatitudePhase_val {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (p : BookPhysicalLatitude h) :
    (bookPhysicalLatitudePhase hh p).val =
      bookSphereHorizontal p.val / (bookPhysicalLatitudeRadius h hh : ℂ) := rfl

/-- The actual latitude and the literal phase normalization are inverse. -/
def bookPhysicalLatitudeHomeomorph {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) :
    BookUnitPhase ≃ₜ BookPhysicalLatitude h where
  toFun := bookPhysicalLatitudeMap hh
  invFun := bookPhysicalLatitudePhase hh
  left_inv u := by
    apply Subtype.ext
    rw [bookPhysicalLatitudePhase_val,bookPhysicalLatitudeMap_horizontal]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (bookPhysicalLatitudeRadius_pos h hh).ne')
  right_inv p := by
    apply Subtype.ext
    apply bookSpherePoint_eq_of_coordinates
    · rw [bookPhysicalLatitudeMap_horizontal,bookPhysicalLatitudePhase_val,mul_comm,div_mul_cancel₀]
      exact Complex.ofReal_ne_zero.mpr (bookPhysicalLatitudeRadius_pos h hh).ne'
    · exact p.property.symm
  continuous_toFun :=
    (bookCylinderLatitude_continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  continuous_invFun :=
    ((bookSphereHorizontal_continuous.comp continuous_subtype_val).div_const
      (bookPhysicalLatitudeRadius h hh : ℂ)).subtype_mk _

def bookLatitudeNorthRadius (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) : ℝ :=
  bookPhysicalLatitudeRadius h hh / (1+h)

theorem bookLatitudeNorthRadius_pos (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    0 < bookLatitudeNorthRadius h hh :=
  div_pos (bookPhysicalLatitudeRadius_pos h hh) (by linarith [hh.1])

theorem bookPhysicalLatitude_north_source {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (p : BookPhysicalLatitude h) : p.val ∈ bookNorthSphereChart.source := by
  rw [bookNorthSphereChart_source]
  change -1 < bookSphereHeight p.val
  rw [p.property]
  exact hh.1

theorem bookPhysicalLatitude_north {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (u : BookUnitPhase) :
    bookNorthSphereChart (bookPhysicalLatitudeHomeomorph hh u).val =
      (bookLatitudeNorthRadius h hh : ℂ) * u.val := by
  change bookNorthSphereChart (bookPhysicalLatitudeMap hh u).val =
    (bookLatitudeNorthRadius h hh : ℂ)*u.val
  rw [bookNorthSphereChart_apply,bookPhysicalLatitudeMap_horizontal]
  rw [(bookPhysicalLatitudeMap hh u).property,bookLatitudeNorthRadius,Complex.ofReal_div]
  rw [div_mul_eq_mul_div]

theorem bookPhysicalLatitude_south {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (u : BookUnitPhase) :
    bookSouthSphereChart (bookPhysicalLatitudeHomeomorph hh u).val =
      ((bookPhysicalLatitudeRadius h hh / (1-h) : ℝ) : ℂ) * conj u.val := by
  change bookSouthSphereChart (bookPhysicalLatitudeMap hh u).val = _
  rw [bookSouthSphereChart_apply,bookPhysicalLatitudeMap_horizontal,
    (bookPhysicalLatitudeMap hh u).property,map_mul,Complex.conj_ofReal,Complex.ofReal_div]
  rw [div_mul_eq_mul_div]

theorem bookPhysicalLatitude_north_inverse {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (p : BookPhysicalLatitude h) :
    ((bookPhysicalLatitudeHomeomorph hh).symm p).val =
      bookNorthSphereChart p.val / (bookLatitudeNorthRadius h hh : ℂ) := by
  let H := bookPhysicalLatitudeHomeomorph hh
  have e := bookPhysicalLatitude_north hh (H.symm p)
  rw [H.apply_symm_apply] at e
  rw [e]
  exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (bookLatitudeNorthRadius_pos h hh).ne')).symm

theorem bookPhysicalLatitude_north_parametrization {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1)
    (u : BookUnitPhase) :
    (bookPhysicalLatitudeHomeomorph hh u).val =
      bookNorthSphereChart.symm ((bookLatitudeNorthRadius h hh : ℂ)*u.val) := by
  rw [← bookPhysicalLatitude_north hh u,bookNorthSphereChart.left_inv
    (bookPhysicalLatitude_north_source hh _)]

def bookLatitudeBasePhase : BookUnitPhase := bookPhasePoint 1 (by simp)

theorem bookPhysicalLatitude_clock {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    (bookPhysicalLatitudeHomeomorph hh (bookSpherePeriodPhase t)).val =
      bookSphereRealRotation t (bookPhysicalLatitudeHomeomorph hh bookLatitudeBasePhase).val := by
  apply bookSpherePoint_eq_of_coordinates
  · change bookSphereHorizontal (bookPhysicalLatitudeMap hh (bookSpherePeriodPhase t)).val = _
    rw [bookSphereRealRotation_horizontal]
    change bookSphereHorizontal (bookPhysicalLatitudeMap hh (bookSpherePeriodPhase t)).val =
      P t * bookSphereHorizontal (bookPhysicalLatitudeMap hh bookLatitudeBasePhase).val
    rw [bookPhysicalLatitudeMap_horizontal,bookPhysicalLatitudeMap_horizontal]
    change (bookPhysicalLatitudeRadius h hh : ℂ)*P t =
      P t*((bookPhysicalLatitudeRadius h hh : ℂ)*1)
    rw [mul_one,mul_comm]
  · rw [bookSphereRealRotation_height]
    exact ((bookPhysicalLatitudeHomeomorph hh (bookSpherePeriodPhase t)).property).trans
      ((bookPhysicalLatitudeHomeomorph hh bookLatitudeBasePhase).property).symm

theorem bookSphere_horizontal_ne_iff_open (p : BookRoundSphere) :
    bookSphereHorizontal p ≠ 0 ↔ bookSphereHeight p ∈ Ioo (-1 : ℝ) 1 := by
  have E := bookSphere_coordinates_energy p
  have H := bookSphereHeight_mem p
  constructor
  · intro hz
    have hp := Complex.normSq_pos.mpr hz
    refine ⟨lt_of_le_of_ne H.1 ?_,lt_of_le_of_ne H.2 ?_⟩
    · intro he
      rw [← he] at E
      nlinarith
    · intro he
      rw [he] at E
      nlinarith
  · intro hh hz
    have h1 : 0 < 1 + bookSphereHeight p := by linarith [hh.1]
    have h2 : 0 < 1 - bookSphereHeight p := by linarith [hh.2]
    rw [hz,Complex.normSq_zero,zero_add] at E
    nlinarith [mul_pos h1 h2]

/-- At any genuine regular-height point the clock returns precisely
at integral times. No effective action on either pole is inferred. -/
theorem bookPhysicalLatitude_clock_eq_iff {p : BookRoundSphere}
    (hp : bookSphereHeight p ∈ Ioo (-1 : ℝ) 1) (t s : ℝ) :
    bookSphereRealRotation t p = bookSphereRealRotation s p ↔ ∃ n : ℤ, t = s + (n : ℝ) := by
  have hz := (bookSphere_horizontal_ne_iff_open p).mpr hp
  constructor
  · intro h
    have he := congrArg bookSphereHorizontal h
    simp only [bookSphereRealRotation_horizontal] at he
    exact (phaseClock_eq_iff_int t s).mp (mul_right_cancel₀ hz he)
  · intro ht
    apply bookSpherePoint_eq_of_coordinates
    · simp only [bookSphereRealRotation_horizontal]
      exact congrArg (fun z : ℂ => z * bookSphereHorizontal p) ((phaseClock_eq_iff_int t s).mpr ht)
    · simp only [bookSphereRealRotation_height]

/-- In this original fiber subtype, the orbit of the positive base
phase is the whole physical latitude. -/
theorem bookPhysicalLatitude_eq_clockOrbit (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    bookSphereHeight ⁻¹' ({h} : Set ℝ) =
      range (fun t : ℝ => bookSphereRealRotation t (bookPhysicalLatitudeHomeomorph hh bookLatitudeBasePhase).val) := by
  ext p
  constructor
  · intro hp
    have h0 : bookSphereHeight p = h := hp
    let H := bookPhysicalLatitudeHomeomorph hh
    obtain ⟨t, ht⟩ := phaseClock_surjective (H.symm ⟨p,h0⟩)
    exact ⟨t,(bookPhysicalLatitude_clock hh t).symm.trans
      (congrArg (fun u : BookUnitPhase => (H u).val) ht |>.trans
        (congrArg Subtype.val (H.apply_symm_apply ⟨p,h0⟩)))⟩
  · rintro ⟨t,rfl⟩
    change bookSphereHeight
      (bookSphereRealRotation t (bookPhysicalLatitudeHomeomorph hh bookLatitudeBasePhase).val) = h
    rw [bookSphereRealRotation_height]
    exact (bookPhysicalLatitudeHomeomorph hh bookLatitudeBasePhase).property

#print axioms bookPhysicalLatitudeRadius_pos
#print axioms bookPhysicalLatitude_horizontal_norm
#print axioms bookPhysicalLatitudeHomeomorph
#print axioms bookPhysicalLatitude_north
#print axioms bookPhysicalLatitude_south
#print axioms bookPhysicalLatitude_north_inverse
#print axioms bookPhysicalLatitude_north_parametrization
#print axioms bookPhysicalLatitude_clock
#print axioms bookSphere_horizontal_ne_iff_open
#print axioms bookPhysicalLatitude_clock_eq_iff
#print axioms bookPhysicalLatitude_eq_clockOrbit
end CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude

