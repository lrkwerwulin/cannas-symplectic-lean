import CannasHarness.Chapter25ActualDeterminantalLinkRetract
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.GroupAction.Defs

/-! The effective opposite-weight circle acts on the actual product of
two unit rows in its balanced zero-level. This file does not identify
any gauge-theoretic germ. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch25Conifold

def unitRowSet : Set Row := {r | rowSquare r = 1}
abbrev UnitRow := ↥unitRowSet
abbrev UnitPair := UnitRow × UnitRow

theorem normalizedLiteralMomentLevel (u v : Row) :
    (rowSquare u - rowSquare v)/2 = 0 ∧ rowSquare u + rowSquare v = 2 ↔
      rowSquare u = 1 ∧ rowSquare v = 1 := by
  constructor
  · rintro ⟨hbal,hrad⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hu,hv⟩
    rw [hu,hv]
    norm_num

def scaleRow (z : ℂ) (r : Row) : Row := (z*r.1,z*r.2)

theorem rowSquare_scaleRow (z : ℂ) (r : Row) :
    rowSquare (scaleRow z r) = Complex.normSq z * rowSquare r := by
  simp only [rowSquare,scaleRow,Complex.normSq_mul]
  ring

theorem scaleRow_one (r : Row) : scaleRow 1 r = r := by
  simp [scaleRow]

theorem scaleRow_mul (x y : ℂ) (r : Row) :
    scaleRow x (scaleRow y r) = scaleRow (x*y) r := by
  simp [scaleRow,mul_assoc]

theorem scaleRow_continuous : Continuous (fun p : ℂ × Row => scaleRow p.1 p.2) := by
  unfold scaleRow
  fun_prop

theorem unitRowSet_compact : IsCompact unitRowSet := by
  refine (isCompact_closedBall (0 : Row) 1).of_isClosed_subset
    (isClosed_singleton.preimage rowSquare_continuous) ?_
  intro r hr
  have hh : Complex.normSq r.1 + Complex.normSq r.2 = 1 := hr
  have h0 (x : ℂ) (hx : Complex.normSq x ≤ 1) : ‖x‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at hx
    nlinarith [norm_nonneg x]
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨h0 _ (by linarith [Complex.normSq_nonneg r.2]),
    h0 _ (by linarith [Complex.normSq_nonneg r.1])⟩

instance unitRowCompactSpace : CompactSpace UnitRow := isCompact_iff_compactSpace.mp unitRowSet_compact

def phaseRow (z : Circle) (r : UnitRow) : UnitRow :=
  ⟨scaleRow (z : ℂ) r.val,by
    change rowSquare (scaleRow (z : ℂ) r.val) = 1
    rw [rowSquare_scaleRow,Circle.normSq_coe,one_mul]
    exact r.property⟩

def phaseAction (z : Circle) (p : UnitPair) : UnitPair :=
  (phaseRow z p.1,phaseRow z⁻¹ p.2)

private theorem phaseRow_one (r : UnitRow) : phaseRow 1 r = r :=
  Subtype.ext (scaleRow_one r.val)

private theorem phaseRow_mul (x y : Circle) (r : UnitRow) :
    phaseRow (x*y) r = phaseRow x (phaseRow y r) :=
  Subtype.ext (scaleRow_mul (x : ℂ) (y : ℂ) r.val).symm

instance oppositePhaseMulAction : MulAction Circle UnitPair where
  smul := phaseAction
  one_smul p := by
    change phaseAction 1 p = p
    simp only [phaseAction,inv_one,phaseRow_one]
  mul_smul x y p := by
    change phaseAction (x*y) p = phaseAction x (phaseAction y p)
    apply Prod.ext
    · exact phaseRow_mul x y p.1
    · change phaseRow (x*y)⁻¹ p.2 = phaseRow x⁻¹ (phaseRow y⁻¹ p.2)
      rw [mul_inv_rev,mul_comm y⁻¹ x⁻¹]
      exact phaseRow_mul x⁻¹ y⁻¹ p.2

theorem oppositePhase_smul_coordinates (z : Circle) (p : UnitPair) :
    ((z • p).1.val,(z • p).2.val) =
      ((((z : ℂ)*p.1.val.1),((z : ℂ)*p.1.val.2)),
       ((((z : ℂ)⁻¹)*p.2.val.1),(((z : ℂ)⁻¹)*p.2.val.2))) := rfl

theorem phaseRow_continuous : Continuous (fun p : Circle × UnitRow => phaseRow p.1 p.2) :=
  (scaleRow_continuous.comp <| (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem oppositePhase_continuous : Continuous (fun p : Circle × UnitPair => p.1 • p.2) :=
  (phaseRow_continuous.comp <| continuous_fst.prodMk continuous_snd.fst).prodMk
    (phaseRow_continuous.comp <| continuous_fst.inv.prodMk continuous_snd.snd)

def outer (u v : Row) : Mat :=
  ((u.1*v.1,u.1*v.2),(u.2*v.1,u.2*v.2))

theorem outer_determinant (u v : Row) : determinant (outer u v) = 0 := by
  unfold determinant outer
  ring

theorem outer_square (u v : Row) : frobSquare (outer u v) = rowSquare u * rowSquare v := by
  simp only [frobSquare,rowSquare,outer,Complex.normSq_mul]
  ring

theorem outer_continuous : Continuous (fun p : Row × Row => outer p.1 p.2) := by
  unfold outer
  fun_prop

theorem outer_scale_inverse (z : ℂ) (hz : z ≠ 0) (u v : Row) :
    outer (scaleRow z u) (scaleRow z⁻¹ v) = outer u v := by
  have he (a b : ℂ) : (z*a)*(z⁻¹*b) = a*b := by
    calc
      (z*a)*(z⁻¹*b) = (z*z⁻¹)*(a*b) := by ring
      _ = a*b := by rw [mul_inv_cancel₀ hz,one_mul]
  simp [outer,scaleRow,he]

def pairToDetLink (p : UnitPair) : matrixLink :=
  ⟨outer p.1.val p.2.val,outer_determinant _ _,by
    rw [outer_square,p.1.property,p.2.property,mul_one]⟩

theorem pairToDetLink_continuous : Continuous pairToDetLink :=
  (outer_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem pairToDetLink_invariant (z : Circle) (p : UnitPair) :
    pairToDetLink (z • p) = pairToDetLink p :=
  Subtype.ext (outer_scale_inverse (z : ℂ) (Circle.coe_ne_zero z) p.1.val p.2.val)

#print axioms normalizedLiteralMomentLevel
#print axioms unitRowSet_compact
#print axioms oppositePhase_smul_coordinates
#print axioms oppositePhase_continuous
#print axioms outer_determinant
#print axioms outer_square
#print axioms pairToDetLink_invariant
end CannasHarness.Smooth.Ch25Conifold
