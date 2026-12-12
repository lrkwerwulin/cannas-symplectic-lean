import CannasHarness.Chapter05NativePlaneDisplacementAngle

/-! Radial retraction of an actual asymmetric rectangular cell minus
one interior point. All four sides remain pointwise fixed during the
whole continuous deformation. The explicit gauge measures the first
side reached, including ties at the corners. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05PuncturedRectangleRadialRetraction
open Set Function Topology unitInterval
open Ch05NativePlaneDisplacementAngle

structure RectangleExtents where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  left_pos : 0 < left
  right_pos : 0 < right
  bottom_pos : 0 < bottom
  top_pos : 0 < top

def rectangleGauge (b : RectangleExtents) (p : VectorPlane) : ℝ :=
  max (max (-p.1 / b.left) (p.1 / b.right)) (max (-p.2 / b.bottom) (p.2 / b.top))

theorem rectangleGauge_continuous (b : RectangleExtents) : Continuous (rectangleGauge b) :=
  ((continuous_fst.neg.div_const _).max (continuous_fst.div_const _)).max
    ((continuous_snd.neg.div_const _).max (continuous_snd.div_const _))

theorem rectangleGauge_pos (b : RectangleExtents) {p : VectorPlane} (hp : p ≠ 0) :
    0 < rectangleGauge b p := by
  change p ≠ (0, 0) at hp
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun h => hp (Prod.ext hx h)
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact (div_pos (neg_pos.mpr hy) b.bottom_pos).trans_le
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (div_pos hy b.top_pos).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  · rcases lt_or_gt_of_ne hx with hx | hx
    · exact (div_pos (neg_pos.mpr hx) b.left_pos).trans_le
        ((le_max_left _ _).trans (le_max_left _ _))
    · exact (div_pos hx b.right_pos).trans_le ((le_max_right _ _).trans (le_max_left _ _))

theorem rectangleGauge_le_one (b : RectangleExtents) (p : VectorPlane) :
    rectangleGauge b p ≤ 1 ↔ p.1 ∈ Icc (-b.left) b.right ∧ p.2 ∈ Icc (-b.bottom) b.top := by
  rw [rectangleGauge, max_le_iff, max_le_iff, max_le_iff]
  simp only [mem_Icc, div_le_iff₀ b.left_pos, div_le_iff₀ b.right_pos,
    div_le_iff₀ b.bottom_pos, div_le_iff₀ b.top_pos, one_mul]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  · exact ⟨⟨by linarith, h₂⟩, by linarith, h₄⟩
  · exact ⟨⟨by linarith, h₂⟩, by linarith, h₄⟩

theorem rectangleGauge_lt_one (b : RectangleExtents) (p : VectorPlane) :
    rectangleGauge b p < 1 ↔ p.1 ∈ Ioo (-b.left) b.right ∧ p.2 ∈ Ioo (-b.bottom) b.top := by
  rw [rectangleGauge, max_lt_iff, max_lt_iff, max_lt_iff]
  simp only [mem_Ioo, div_lt_iff₀ b.left_pos, div_lt_iff₀ b.right_pos,
    div_lt_iff₀ b.bottom_pos, div_lt_iff₀ b.top_pos, one_mul]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  · exact ⟨⟨by linarith, h₂⟩, by linarith, h₄⟩
  · exact ⟨⟨by linarith, h₂⟩, by linarith, h₄⟩

theorem rectangleGauge_one_iff_literal_boundary (b : RectangleExtents) (p : VectorPlane) :
    rectangleGauge b p = 1 ↔
    p.1 ∈ Icc (-b.left) b.right ∧ p.2 ∈ Icc (-b.bottom) b.top ∧
      (p.1 = -b.left ∨ p.1 = b.right ∨ p.2 = -b.bottom ∨ p.2 = b.top) := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := (rectangleGauge_le_one b p).mp h.le
    refine ⟨hx, hy, ?_⟩
    by_contra hv
    push Not at hv
    have hlt := (rectangleGauge_lt_one b p).mpr ⟨
      ⟨lt_of_le_of_ne hx.1 hv.1.symm, lt_of_le_of_ne hx.2 hv.2.1⟩,
      ⟨lt_of_le_of_ne hy.1 hv.2.2.1.symm, lt_of_le_of_ne hy.2 hv.2.2.2⟩⟩
    linarith
  · rintro ⟨hx, hy, hb⟩
    have hg := (rectangleGauge_le_one b p).mpr ⟨hx, hy⟩
    refine le_antisymm hg (le_of_not_gt (fun hh => ?_))
    obtain ⟨hhx, hhy⟩ := (rectangleGauge_lt_one b p).mp hh
    rcases hb with (he|he|he|he)
    · exact hhx.1.ne he.symm
    · exact hhx.2.ne he
    · exact hhy.1.ne he.symm
    · exact hhy.2.ne he

theorem rectangleGauge_smul (b : RectangleExtents) (p : VectorPlane) (s : ℝ) (hs : 0 ≤ s) :
    rectangleGauge b (s • p) = s * rectangleGauge b p := by
  unfold rectangleGauge
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_neg, mul_div_assoc]
  simp only [mul_max_of_nonneg _ _ hs]

def radialCoefficient (b : RectangleExtents) (v : I × PuncturedPlane) : ℝ :=
  1 - (v.1 : ℝ) + (v.1 : ℝ) / rectangleGauge b v.2.1

theorem radialCoefficient_pos (b : RectangleExtents) (v : I × PuncturedPlane) :
    0 < radialCoefficient b v := by
  have hg := rectangleGauge_pos b v.2.2
  by_cases ht : (v.1 : ℝ) = 0
  · simp [radialCoefficient, ht]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr v.1.2.2)
      (div_pos (lt_of_le_of_ne v.1.2.1 (Ne.symm ht)) hg)

theorem continuous_radialCoefficient (b : RectangleExtents) : Continuous (radialCoefficient b) := by
  let T : I × PuncturedPlane → ℝ := fun v => v.1
  let G : I × PuncturedPlane → ℝ := fun v => rectangleGauge b v.2.1
  have ht : Continuous T := continuous_subtype_val.comp continuous_fst
  have hG : Continuous G := (rectangleGauge_continuous b).comp
    (continuous_subtype_val.comp continuous_snd)
  exact (continuous_const.sub ht).add (ht.div hG (fun v => (rectangleGauge_pos b v.2.2).ne'))

def radialRectangleHomotopy (b : RectangleExtents) (v : I × PuncturedPlane) : PuncturedPlane :=
  ⟨radialCoefficient b v • v.2.1,
    smul_ne_zero (radialCoefficient_pos b v).ne' v.2.2⟩

theorem continuous_radialRectangleHomotopy (b : RectangleExtents) :
    Continuous (radialRectangleHomotopy b) :=
  ((continuous_radialCoefficient b).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem radialRectangleHomotopy_zero (b : RectangleExtents) (p : PuncturedPlane) :
    radialRectangleHomotopy b (0, p) = p := by
  apply Subtype.ext
  change (1 - (0 : ℝ) + 0 / rectangleGauge b p.1) • p.1 = p.1
  simp

theorem radialRectangleHomotopy_fixed_boundary (b : RectangleExtents) (p : PuncturedPlane)
    (h : rectangleGauge b p.1 = 1) (t : I) : radialRectangleHomotopy b (t,p) = p := by
  apply Subtype.ext
  change (1 - (t : ℝ) + (t : ℝ) / rectangleGauge b p.1) • p.1 = p.1
  rw [h, div_one, sub_add_cancel, one_smul]

theorem radialRectangleHomotopy_gauge (b : RectangleExtents) (v : I × PuncturedPlane) :
    rectangleGauge b (radialRectangleHomotopy b v).1 =
      (1 - (v.1 : ℝ)) * rectangleGauge b v.2.1 + (v.1 : ℝ) := by
  change rectangleGauge b (radialCoefficient b v • v.2.1) = _
  rw [rectangleGauge_smul b _ _ (radialCoefficient_pos b v).le, radialCoefficient, add_mul,
    div_mul_cancel₀ _ (rectangleGauge_pos b v.2.2).ne']

theorem radialRectangleHomotopy_stays_in_closed_rectangle (b : RectangleExtents)
    (v : I × PuncturedPlane) (h : rectangleGauge b v.2.1 ≤ 1) :
    rectangleGauge b (radialRectangleHomotopy b v).1 ≤ 1 := by
  rw [radialRectangleHomotopy_gauge]
  calc
    _ ≤ (1 - (v.1 : ℝ)) * 1 + (v.1 : ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr v.1.2.2)) le_rfl
    _ = 1 := by ring

theorem radialRectangleHomotopy_reaches_boundary (b : RectangleExtents) (p : PuncturedPlane) :
    rectangleGauge b (radialRectangleHomotopy b (1,p)).1 = 1 := by
  rw [radialRectangleHomotopy_gauge]
  change (1 - (1 : ℝ)) * rectangleGauge b p.1 + 1 = 1
  ring

#print axioms rectangleGauge_one_iff_literal_boundary
#print axioms continuous_radialRectangleHomotopy
#print axioms radialRectangleHomotopy_fixed_boundary
#print axioms radialRectangleHomotopy_stays_in_closed_rectangle
#print axioms radialRectangleHomotopy_reaches_boundary
end CannasHarness.Ch05PuncturedRectangleRadialRetraction
