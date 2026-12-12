import CannasHarness.Chapter29IntervalProjectionRegularity
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Actual residual circle and the interval moment coordinate

The residual circle is represented in the original T² by (1,u); its
quotient under g ↦ g₀⁻¹g₁ is exactly u. The map acts on the original
level and descends through the actual diagonal-circle orbit relation.
The moment coordinate is the unique x in the original ambient moment
identity, not a new unrelated affine function on CP1.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Smooth
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalRegularEnergyLevel
open CannasHarness.Chapter29IntervalLiteralLevelReduction
open CannasHarness.Chapter29IntervalProjectionRegularity

def residualRepresentative (u : Circle) : Fin 2 → Circle := ![1,u]

@[simp] theorem residualRepresentative_projection (u : Circle) :
    intervalTorusProjection (residualRepresentative u) = u := by
  simp [intervalTorusProjection,residualRepresentative]

def residualAmbient (u : Circle) (z : C2) : C2 := ![z 0,(u : ℂ)*z 1]

theorem residualAmbient_actualTorus (u : Circle) (z : C2) :
    residualAmbient u z = intervalDiagonalAction (residualRepresentative u) z := by
  funext i
  fin_cases i <;> simp [residualAmbient,intervalDiagonalAction,residualRepresentative]

theorem residualAmbient_mem {a b : ℝ} (u : Circle) {z : C2}
    (hz : z ∈ intervalZeroLevel a b) : residualAmbient u z ∈ intervalZeroLevel a b := by
  rw [residualAmbient_actualTorus]
  exact intervalDiagonalAction_mem hz (residualRepresentative u)

def residualLevel {a b : ℝ} (u : Circle) (p : Level a b) : Level a b :=
  ⟨residualAmbient u p.val,residualAmbient_mem u p.property⟩

theorem residualAmbient_diagonal (u t : Circle) (z : C2) :
    residualAmbient u ((t : ℂ) • z) = (t : ℂ) • residualAmbient u z := by
  funext i
  fin_cases i
  · rfl
  · simp [residualAmbient,Pi.smul_apply,smul_eq_mul]
    ring

theorem residualLevel_related {a b : ℝ} (u : Circle) {p q : Level a b}
    (hpq : CircleRelated p q) : CircleRelated (residualLevel u p) (residualLevel u q) := by
  obtain ⟨t,ht⟩ := hpq
  refine ⟨t,?_⟩
  change (t : ℂ) • residualAmbient u p.val = residualAmbient u q.val
  rw [← residualAmbient_diagonal,ht]

def residualAction {a b : ℝ} (u : Circle) : OrbitQuotient a b → OrbitQuotient a b :=
  Quotient.lift (fun p : Level a b ↦ Quotient.mk (circleSetoid a b) (residualLevel u p))
    (fun _ _ h ↦ Quotient.sound (residualLevel_related u h))

@[simp] theorem residualAction_mk {a b : ℝ} (u : Circle) (p : Level a b) :
    residualAction u (originalProjection a b p) = originalProjection a b (residualLevel u p) := rfl

@[simp] theorem residualAction_one {a b : ℝ} (q : OrbitQuotient a b) : residualAction 1 q = q := by
  induction q using Quotient.inductionOn with
  | h p =>
    apply congrArg (Quotient.mk (circleSetoid a b))
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [residualLevel,residualAmbient]

theorem residualAction_mul {a b : ℝ} (u v : Circle) (q : OrbitQuotient a b) :
    residualAction (u*v) q = residualAction u (residualAction v q) := by
  induction q using Quotient.inductionOn with
  | h p =>
    apply congrArg (Quotient.mk (circleSetoid a b))
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [residualLevel,residualAmbient,Circle.coe_mul,mul_assoc]

/-- The ACTUAL quotient coordinate x selected by the original dual
lattice moment relation. -/
def levelMoment (a b : ℝ) (p : Level a b) : ℝ := a + Real.pi*‖p.val 0‖^2

theorem levelMoment_related {a b : ℝ} {p q : Level a b} (hpq : CircleRelated p q) :
    levelMoment a b p = levelMoment a b q := by
  obtain ⟨u,hu⟩ := hpq
  have h0 := congrFun hu 0
  simp only [Pi.smul_apply,smul_eq_mul] at h0
  simp [levelMoment,←h0]

def residualMoment (a b : ℝ) : OrbitQuotient a b → ℝ :=
  Quotient.lift (levelMoment a b) (fun _ _ h ↦ levelMoment_related h)

@[simp] theorem residualMoment_mk (a b : ℝ) (p : Level a b) :
    residualMoment a b (originalProjection a b p) = levelMoment a b p := rfl

@[simp] theorem residualMoment_action {a b : ℝ} (u : Circle) (q : OrbitQuotient a b) :
    residualMoment a b (residualAction u q) = residualMoment a b q := by
  induction q using Quotient.inductionOn with
  | h p => rfl

theorem levelMoment_ambient (a b : ℝ) (p : Level a b) (i : Fin 2) :
    intervalAmbientMoment a b p.val i = levelMoment a b p * (outwardNormal i : ℝ) := by
  have hp := (mem_intervalZeroLevel_iff a b p.val).mp p.property
  fin_cases i
  · simp [intervalAmbientMoment,levelMoment,supportConstants,outwardNormal]
    ring
  · norm_num [intervalAmbientMoment,levelMoment,supportConstants,outwardNormal]
    linarith

theorem levelMoment_unique (a b : ℝ) (p : Level a b) (x : ℝ)
    (hx : ∀ i : Fin 2, intervalAmbientMoment a b p.val i = x*(outwardNormal i : ℝ)) :
    x = levelMoment a b p := by
  have h0 := hx 0
  have h1 := levelMoment_ambient a b p 0
  norm_num [outwardNormal] at h0 h1
  linarith

/-- Residual character in each of the TWO actual affine quotient charts. -/
def chartCharacter (i : Fin 2) (u : Circle) : ℂ := if i = 0 then (u : ℂ) else (u⁻¹ : Circle)

theorem chartCharacter_ne_zero (i : Fin 2) (u : Circle) : chartCharacter i u ≠ 0 := by
  fin_cases i <;> simp [chartCharacter,Circle.coe_ne_zero]

theorem residualAction_chart {a b : ℝ} (hab : a < b) (i : Fin 2) (u : Circle) (w : ℂ) :
    residualAction u ((orbitChart hab i).symm w) =
      (orbitChart hab i).symm (chartCharacter i u*w) := by
  rw [orbitChart_inverse]
  change originalProjection a b (residualLevel u (normalizedSlice hab i w)) = _
  have hi : (residualLevel u (normalizedSlice hab i w)).val i ≠ 0 := by
    fin_cases i
    · simpa [residualLevel,residualAmbient,normalizedSlice,firstSlicePoint,firstSlice] using
        (Complex.ofReal_ne_zero.mpr (scale_pos hab w).ne')
    · simpa [residualLevel,residualAmbient,normalizedSlice,secondSlicePoint,secondSlice] using
        mul_ne_zero (Circle.coe_ne_zero u) (Complex.ofReal_ne_zero.mpr (scale_pos hab w).ne')
  have hc := (orbitChart hab i).left_inv
    ((orbitChart_mk_mem_source_iff hab i (residualLevel u (normalizedSlice hab i w))).mpr hi)
  change Quotient.mk (circleSetoid a b) (residualLevel u (normalizedSlice hab i w)) = _
  rw [← hc]
  congr 1
  rw [orbitChart_mk]
  fin_cases i
  · simp [residualLevel,residualAmbient,normalizedSlice,firstSlicePoint,firstSlice,chartCharacter]
    field_simp [Complex.ofReal_ne_zero.mpr (scale_pos hab w).ne']
  · simp [residualLevel,residualAmbient,normalizedSlice,secondSlicePoint,secondSlice,chartCharacter,Circle.coe_inv]
    field_simp [Circle.coe_ne_zero u,Complex.ofReal_ne_zero.mpr (scale_pos hab w).ne']

/-- Native chart moment formula, with the original affine constant a or b. -/
def chartMoment (a b : ℝ) (i : Fin 2) (w : ℂ) : ℝ :=
  if i = 0 then a + Real.pi*(scale a b w)^2 else b - Real.pi*(scale a b w)^2

theorem residualMoment_chart {a b : ℝ} (hab : a < b) (i : Fin 2) (w : ℂ) :
    residualMoment a b ((orbitChart hab i).symm w) = chartMoment a b i w := by
  rw [orbitChart_inverse]
  change levelMoment a b (normalizedSlice hab i w) = chartMoment a b i w
  fin_cases i
  · simp [levelMoment,normalizedSlice,firstSlicePoint,firstSlice,chartMoment,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · have h := (mem_intervalZeroLevel_iff a b (secondSlice a b w)).mp (secondSlice_mem hab w)
    simp only [secondSlice,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs] at h
    change a + Real.pi*‖(scale a b w : ℂ)*w‖^2 = b - Real.pi*(scale a b w)^2
    linarith

theorem chartMoment_denominator {a b : ℝ} (hab : a < b) (i : Fin 2) (w : ℂ) :
    chartMoment a b i w = if i = 0 then a + (b-a)/denominator w else b - (b-a)/denominator w := by
  have hs := scale_sq_denominator hab w
  have hr : Real.pi*(scale a b w)^2 = (b-a)/denominator w := by
    apply (eq_div_iff (denominator_pos w).ne').mpr
    rw [mul_assoc,hs]
    field_simp [Real.pi_ne_zero]
  fin_cases i <;> simp [chartMoment,hr]

theorem residualAction_local {a b : ℝ} (hab : a < b) (i : Fin 2) (u : Circle)
    (q : OrbitQuotient a b) (hq : q ∈ (orbitChart hab i).source) :
    residualAction u q = (orbitChart hab i).symm (chartCharacter i u*(orbitChart hab i q)) := by
  nth_rw 1 [← (orbitChart hab i).left_inv hq]
  exact residualAction_chart hab i u (orbitChart hab i q)

theorem residualMoment_local {a b : ℝ} (hab : a < b) (i : Fin 2)
    (q : OrbitQuotient a b) (hq : q ∈ (orbitChart hab i).source) :
    residualMoment a b q = chartMoment a b i (orbitChart hab i q) := by
  nth_rw 1 [← (orbitChart hab i).left_inv hq]
  exact residualMoment_chart hab i (orbitChart hab i q)

theorem levelMoment_mem_Icc (a b : ℝ) (p : Level a b) : levelMoment a b p ∈ Icc a b := by
  have he := (mem_intervalZeroLevel_iff a b p.val).mp p.property
  have h0 : 0 ≤ Real.pi*‖p.val 0‖^2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  have h1 : 0 ≤ Real.pi*‖p.val 1‖^2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  constructor <;> dsimp [levelMoment] <;> nlinarith

/-- The ACTUAL quotient moment image is exactly the original interval. -/
theorem residualMoment_range {a b : ℝ} (_hab : a < b) :
    Set.range (residualMoment a b) = Icc a b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    obtain ⟨p,rfl⟩ := originalProjection_surjective a b q
    exact levelMoment_mem_Icc a b p
  · intro x hx
    let z : C2 := ![(Real.sqrt ((x-a)/Real.pi) : ℂ),(Real.sqrt ((b-x)/Real.pi) : ℂ)]
    have h0 : ‖z 0‖^2 = (x-a)/Real.pi := by
      simp [z,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx.1) Real.pi_pos.le)]
    have h1 : ‖z 1‖^2 = (b-x)/Real.pi := by
      simp [z,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx.2) Real.pi_pos.le)]
    have hz : z ∈ intervalZeroLevel a b := by
      apply (mem_intervalZeroLevel_iff a b z).mpr
      rw [h0,h1]
      field_simp [Real.pi_ne_zero]
      ring
    refine ⟨originalProjection a b (⟨z,hz⟩ : Level a b),?_⟩
    change a + Real.pi*‖z 0‖^2 = x
    rw [h0]
    field_simp [Real.pi_ne_zero]
    ring

/-- The period-one parameter, NOT the radians parameter t ↦ exp(it). -/
def unitPeriodCircle (t : ℝ) : Circle := Circle.exp (2*Real.pi*t)

@[simp] theorem unitPeriodCircle_zero : unitPeriodCircle 0 = 1 := by simp [unitPeriodCircle]

theorem unitPeriodCircle_periodic : Function.Periodic unitPeriodCircle 1 := by
  intro t
  change Circle.exp (2*Real.pi*(t+1)) = Circle.exp (2*Real.pi*t)
  rw [show 2*Real.pi*(t+1) = 2*Real.pi*t+2*Real.pi by ring,Circle.exp_add_two_pi]

end CannasHarness.Chapter29IntervalResidualAction
