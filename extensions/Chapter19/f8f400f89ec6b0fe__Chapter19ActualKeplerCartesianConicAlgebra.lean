import CannasHarness.Chapter19ActualKeplerFocusDirectrix

/-! Exact Cartesian scalar equations of the signed focal locus.
No squared equation is used without checking its correct branch. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

noncomputable section
namespace CannasHarness.Chapter19ActualKeplerRungeLenz

/-- The real Cartesian conic equation before completing the square. -/
def actualKeplerCartesianQuadric (b e x y : ℝ) : ℝ :=
  (1-e^2)*x^2 + y^2 + 2*b*e*x

theorem actualKeplerCartesianQuadric_iff_square (b e x y : ℝ) :
    actualKeplerCartesianQuadric b e x y = b^2 ↔ x^2+y^2 = (b-e*x)^2 := by
  unfold actualKeplerCartesianQuadric
  constructor <;> intro h <;> nlinarith only [h]

private theorem cartesian_abs_abscissa_le_radius {r x y : ℝ} (hr : 0≤r) (hrr : r^2=x^2+y^2) :
    |x| ≤ r := by
  apply (sq_le_sq₀ (abs_nonneg x) hr).1
  rw [sq_abs,hrr]
  exact le_add_of_nonneg_right (sq_nonneg y)

private theorem cartesian_quadric_abs_radius {b e r x y : ℝ} (hr : 0≤r) (hrr : r^2=x^2+y^2)
    (hQ : actualKeplerCartesianQuadric b e x y = b^2) :
    r = |b-e*x| := by
  apply (sq_eq_sq₀ hr (abs_nonneg _)).1
  rw [sq_abs,hrr]
  exact (actualKeplerCartesianQuadric_iff_square b e x y).1 hQ

/-- The signed focal equation is equivalent to the literal
Cartesian quadric with the positive sign requirement. -/
theorem actualKeplerCartesian_signed_focus_iff {b e r x y : ℝ}
    (hb : 0<b) (hr : 0≤r) (hrr : r^2=x^2+y^2) :
    r+e*x=b ↔ 0<b-e*x ∧ actualKeplerCartesianQuadric b e x y = b^2 := by
  constructor
  · intro h
    have hR : r = b-e*x := by linarith only [h]
    have hp : 0<r := by
      by_contra H
      have hzero : r=0 := le_antisymm (le_of_not_gt H) hr
      have hz : x^2=0 := le_antisymm (by nlinarith only [hrr,hzero,sq_nonneg y]) (sq_nonneg x)
      have hx : x=0 := sq_eq_zero_iff.1 hz
      rw [hzero,hx,mul_zero,add_zero] at h
      exact hb.ne' h.symm
    refine ⟨by rwa [← hR],(actualKeplerCartesianQuadric_iff_square b e x y).2 ?_⟩
    exact hrr.symm.trans (congrArg (fun a : ℝ => a^2) hR)
  · rintro ⟨hp,hQ⟩
    have hR := cartesian_quadric_abs_radius hr hrr hQ
    rw [abs_of_pos hp] at hR
    linarith only [hR]

/-- When eccentricity is at most one, the squared curve cannot
contain an unwanted sign branch. -/
theorem actualKeplerCartesian_quadric_signed_of_le_one {b e r x y : ℝ}
    (hb : 0<b) (he : 0<e) (he1 : e≤1) (hr : 0≤r) (hrr : r^2=x^2+y^2)
    (hQ : actualKeplerCartesianQuadric b e x y = b^2) :
    0<b-e*x := by
  by_contra H
  have hnegative : b-e*x≤0 := le_of_not_gt H
  have hxpos : 0<x := (mul_pos_iff_of_pos_left he).1 (by linarith only [hnegative,hb])
  have hx := cartesian_abs_abscissa_le_radius hr hrr
  have hR := cartesian_quadric_abs_radius hr hrr hQ
  rw [hR,abs_of_pos hxpos,abs_of_nonpos hnegative] at hx
  have hmul := mul_le_mul_of_nonneg_right he1 hxpos.le
  linarith only [hb,hx,hmul]

/-- The sign selects the left branch, with its exact limiting
abscissa. This criterion is valid on the native squared curve. -/
theorem actualKeplerCartesian_signed_iff_left_cut {b e r x y : ℝ}
    (hb : 0<b) (he : 0<e) (hr : 0≤r) (hrr : r^2=x^2+y^2)
    (hQ : actualKeplerCartesianQuadric b e x y = b^2) :
    0<b-e*x ↔ x≤b/(e+1) := by
  have hep : 0<e+1 := by linarith only [he]
  constructor
  · intro hp
    have hR := cartesian_quadric_abs_radius hr hrr hQ
    rw [abs_of_pos hp] at hR
    have hx := (le_abs_self x).trans (cartesian_abs_abscissa_le_radius hr hrr)
    apply (le_div_iff₀ hep).2
    rw [mul_add,mul_one]
    nlinarith only [hR,hx]
  · intro hcut
    have hc := (le_div_iff₀ hep).1 hcut
    rw [mul_add,mul_one] at hc
    by_contra H
    have hz : b-e*x≤0 := le_of_not_gt H
    have hxpos : 0<x := (mul_pos_iff_of_pos_left he).1 (by linarith only [hz,hb])
    nlinarith only [hc,hz,hxpos]

/-- The other hyperbolic branch is separated by the true right
vertex and can never be another part of the original signed orbit. -/
theorem actualKeplerCartesian_right_branch_cut {b e r x y : ℝ}
    (hb : 0<b) (he : 1<e) (hr : 0≤r) (hrr : r^2=x^2+y^2)
    (hQ : actualKeplerCartesianQuadric b e x y = b^2) :
    b-e*x≤0 ↔ b/(e-1)≤x := by
  have hδ : 0<e-1 := sub_pos.2 he
  constructor
  · intro hz
    have hR := cartesian_quadric_abs_radius hr hrr hQ
    rw [abs_of_nonpos hz] at hR
    have hx := (le_abs_self x).trans (cartesian_abs_abscissa_le_radius hr hrr)
    apply (div_le_iff₀ hδ).2
    rw [mul_sub,mul_one]
    nlinarith only [hR,hx]
  · intro hcut
    have hc := (div_le_iff₀ hδ).1 hcut
    rw [mul_sub,mul_one] at hc
    have hxp : 0<x := (mul_pos_iff_of_pos_right hδ).1
      (hb.trans_le ((div_le_iff₀ hδ).1 hcut))
    nlinarith only [hc,hxp]

theorem actualKeplerCartesian_ellipse_iff {b e x y : ℝ} (he : 0<e) (he1 : e<1) :
    actualKeplerCartesianQuadric b e x y = b^2 ↔
    (1-e^2)*(x+b*e/(1-e^2))^2+y^2 = b^2/(1-e^2) := by
  have hp : 0<1+e := by linarith only [he]
  have hd : 0<1-e^2 := by nlinarith only [mul_pos (sub_pos.2 he1) hp]
  have hdiff : (1-e^2)*(x+b*e/(1-e^2))^2+y^2 - b^2/(1-e^2) =
      actualKeplerCartesianQuadric b e x y - b^2 := by
    unfold actualKeplerCartesianQuadric
    field_simp [hd.ne']
    ring
  constructor <;> intro h <;> linarith only [hdiff,h]

theorem actualKeplerCartesian_parabola_iff (b x y : ℝ) :
    actualKeplerCartesianQuadric b 1 x y = b^2 ↔
    y^2 = 2*b*(b/2-x) := by
  unfold actualKeplerCartesianQuadric
  constructor <;> intro h <;> nlinarith only [h]

theorem actualKeplerCartesian_hyperbola_iff {b e x y : ℝ} (he : 1<e) :
    actualKeplerCartesianQuadric b e x y = b^2 ↔
    (e^2-1)*(x-b*e/(e^2-1))^2-y^2 = b^2/(e^2-1) := by
  have hp : 0<e+1 := by linarith only [he]
  have hd : 0<e^2-1 := by nlinarith only [mul_pos (sub_pos.2 he) hp]
  have hdiff : (e^2-1)*(x-b*e/(e^2-1))^2-y^2 - b^2/(e^2-1) =
      b^2 - actualKeplerCartesianQuadric b e x y := by
    unfold actualKeplerCartesianQuadric
    field_simp [hd.ne']
    ring
  constructor <;> intro h <;> linarith only [hdiff,h]

/-- Standard real equation in each genuine geometric regime.
The hyperbolic case includes the original left branch, not its reflection. -/
def actualKeplerStandardConic (b e x y : ℝ) : Prop :=
  (e<1 ∧ (1-e^2)*(x+b*e/(1-e^2))^2+y^2 = b^2/(1-e^2)) ∨
  (e=1 ∧ y^2=2*b*(b/2-x)) ∨
  (1<e ∧ (e^2-1)*(x-b*e/(e^2-1))^2-y^2=b^2/(e^2-1) ∧ x≤b/(e+1))

theorem actualKeplerCartesian_focal_iff_normalForms {b e r x y : ℝ}
    (hb : 0<b) (he : 0<e) (hr : 0≤r) (hrr : r^2=x^2+y^2) :
    r+e*x=b ↔ actualKeplerStandardConic b e x y := by
  have hI := actualKeplerCartesian_signed_focus_iff (e:=e) hb hr hrr
  constructor
  · intro h
    rcases hI.1 h with ⟨hSide,hQ⟩
    rcases lt_trichotomy e 1 with hsmall | heq | hlarge
    · exact Or.inl ⟨hsmall,(actualKeplerCartesian_ellipse_iff he hsmall).1 hQ⟩
    · rw [heq] at hQ
      exact Or.inr (Or.inl ⟨heq,(actualKeplerCartesian_parabola_iff b x y).1 hQ⟩)
    · exact Or.inr (Or.inr ⟨hlarge,(actualKeplerCartesian_hyperbola_iff hlarge).1 hQ,
        (actualKeplerCartesian_signed_iff_left_cut hb he hr hrr hQ).1 hSide⟩)
  · rintro (⟨hsmall,hE⟩ | ⟨heq,hP⟩ | ⟨hlarge,hH,hleft⟩)
    · have hQ := (actualKeplerCartesian_ellipse_iff he hsmall).2 hE
      exact hI.2 ⟨actualKeplerCartesian_quadric_signed_of_le_one hb he hsmall.le hr hrr hQ,hQ⟩
    · have hQ : actualKeplerCartesianQuadric b e x y = b^2 := by
        rw [heq]
        exact (actualKeplerCartesian_parabola_iff b x y).2 hP
      exact hI.2 ⟨actualKeplerCartesian_quadric_signed_of_le_one hb he heq.le hr hrr hQ,hQ⟩
    · have hQ := (actualKeplerCartesian_hyperbola_iff hlarge).2 hH
      exact hI.2 ⟨(actualKeplerCartesian_signed_iff_left_cut hb he hr hrr hQ).2 hleft,hQ⟩

#print axioms actualKeplerCartesianQuadric_iff_square
#print axioms actualKeplerCartesian_signed_focus_iff
#print axioms actualKeplerCartesian_quadric_signed_of_le_one
#print axioms actualKeplerCartesian_signed_iff_left_cut
#print axioms actualKeplerCartesian_right_branch_cut
#print axioms actualKeplerCartesian_ellipse_iff
#print axioms actualKeplerCartesian_parabola_iff
#print axioms actualKeplerCartesian_hyperbola_iff
#print axioms actualKeplerCartesian_focal_iff_normalForms
end CannasHarness.Chapter19ActualKeplerRungeLenz
