import CannasHarness.Chapter25ActualBalancedLinkPhaseQuotient
import CannasHarness.Chapter25ActualPuncturedDeterminantalCone

/-! The full balanced level and its actual opposite-phase action,
including the common zero. The outer product has precisely orbit fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch25Conifold

def balancedLevel : Set Mat := {p | rowSquare p.1 = rowSquare p.2}
abbrev BalancedLevel := ↥balancedLevel

theorem balancedLevel_closed : IsClosed balancedLevel :=
  isClosed_eq (rowSquare_continuous.comp continuous_fst) (rowSquare_continuous.comp continuous_snd)

theorem rowSquare_nonneg (u : Row) : 0 ≤ rowSquare u :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem rowSquare_zero (u : Row) : rowSquare u = 0 ↔ u = 0 := by
  obtain ⟨a,b⟩ := u
  change Complex.normSq a + Complex.normSq b = 0 ↔ (a,b) = 0
  constructor
  · intro h
    have ha := Complex.normSq_eq_zero.mp (show Complex.normSq a = 0 by
      linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b])
    have hb := Complex.normSq_eq_zero.mp (show Complex.normSq b = 0 by
      linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b])
    simp [ha,hb]
  · intro h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : b = 0 := congrArg Prod.snd h
    simp [ha,hb]

def scaleRows (a : ℂ) (p : Mat) : Mat := (scaleRow a p.1,scaleRow a p.2)

private theorem scaleRows_mul (a b : ℂ) (p : Mat) :
    scaleRows a (scaleRows b p) = scaleRows (a*b) p :=
  Prod.ext (scaleRow_mul _ _ _) (scaleRow_mul _ _ _)

private theorem scaleRows_one (p : Mat) : scaleRows 1 p = p :=
  Prod.ext (scaleRow_one _) (scaleRow_one _)

def phaseRows (z : Circle) (p : Mat) : Mat :=
  (scaleRow (z : ℂ) p.1,scaleRow ((z : ℂ)⁻¹) p.2)

private theorem scaleRows_phaseRows (a : ℂ) (z : Circle) (p : Mat) :
    scaleRows a (phaseRows z p) = phaseRows z (scaleRows a p) := by
  change (scaleRow a (scaleRow (z : ℂ) p.1),scaleRow a (scaleRow ((z : ℂ)⁻¹) p.2)) =
    (scaleRow (z : ℂ) (scaleRow a p.1),scaleRow ((z : ℂ)⁻¹) (scaleRow a p.2))
  simp only [scaleRow_mul,mul_comm a]

def balancedPhase (z : Circle) (p : BalancedLevel) : BalancedLevel :=
  ⟨phaseRows z p.val,by
    change rowSquare (scaleRow (z : ℂ) p.val.1) =
      rowSquare (scaleRow ((z : ℂ)⁻¹) p.val.2)
    rw [rowSquare_scaleRow,rowSquare_scaleRow,Complex.normSq_inv,Circle.normSq_coe,inv_one,
      one_mul,one_mul]
    exact p.property⟩

instance fullBalancedMulAction : MulAction Circle BalancedLevel where
  smul := balancedPhase
  one_smul p := by
    exact Subtype.ext (by
      change phaseRows 1 p.val = p.val
      simpa only [phaseRows,Circle.coe_one,inv_one,scaleRows] using scaleRows_one p.val)
  mul_smul x y p := by
    apply Subtype.ext
    change phaseRows (x*y) p.val = phaseRows x (phaseRows y p.val)
    apply Prod.ext
    · exact (scaleRow_mul (x : ℂ) (y : ℂ) p.val.1).symm
    · change scaleRow (((x : ℂ)*(y : ℂ))⁻¹) p.val.2 =
        scaleRow ((x : ℂ)⁻¹) (scaleRow ((y : ℂ)⁻¹) p.val.2)
      rw [mul_inv_rev,mul_comm ((y : ℂ)⁻¹) ((x : ℂ)⁻¹)]
      exact (scaleRow_mul ((x : ℂ)⁻¹) ((y : ℂ)⁻¹) p.val.2).symm

theorem fullBalancedPhase_continuous :
    Continuous (fun p : Circle × BalancedLevel => p.1 • p.2) := by
  have hz : Continuous (fun p : Circle × BalancedLevel => (p.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hi : Continuous (fun p : Circle × BalancedLevel => p.1⁻¹) := continuous_fst.inv
  have hz' : Continuous (fun p : Circle × BalancedLevel => (↑p.1⁻¹ : ℂ)) :=
    (show Continuous ((↑) : Circle → ℂ) from continuous_subtype_val).comp hi
  have hp : Continuous (fun p : Circle × BalancedLevel => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact ((scaleRow_continuous.comp (hz.prodMk hp.fst)).prodMk
    (scaleRow_continuous.comp (hz'.prodMk hp.snd))).subtype_mk _

def balancedZero : BalancedLevel := ⟨0,rfl⟩
def coneZero : ↥matrixCone := ⟨0,by simp [matrixCone,determinant]⟩

def balancedToCone (p : BalancedLevel) : ↥matrixCone :=
  ⟨outer p.val.1 p.val.2,outer_determinant _ _⟩

theorem balancedToCone_at_zero : balancedToCone balancedZero = coneZero := by
  apply Subtype.ext
  change outer 0 0 = 0
  simp [outer]

theorem balancedToCone_invariant (z : Circle) (p : BalancedLevel) :
    balancedToCone (z • p) = balancedToCone p :=
  Subtype.ext (outer_scale_inverse (z : ℂ) (Circle.coe_ne_zero z) _ _)

theorem balancedToCone_continuous : Continuous balancedToCone :=
  (outer_continuous.comp continuous_subtype_val).subtype_mk _

theorem balancedToCone_radius (p : BalancedLevel) :
    matrixRadius (balancedToCone p).val = rowSquare p.val.1 := by
  change Real.sqrt (frobSquare (outer p.val.1 p.val.2)) = rowSquare p.val.1
  have he : rowSquare p.val.1 = rowSquare p.val.2 := p.property
  rw [outer_square,← he,← pow_two,Real.sqrt_sq (rowSquare_nonneg _)]

private theorem outer_scaleRows (a : ℂ) (p : Mat) :
    outer (scaleRows a p).1 (scaleRows a p).2 = scaleRows (a*a) (outer p.1 p.2) := by
  have h (x y : ℂ) : (a*x)*(a*y) = (a*a)*(x*y) := by ring
  simp only [scaleRows,scaleRow,outer,h]

private def unitPairValues (p : UnitPair) : Mat := (p.1.val,p.2.val)

theorem balancedToCone_surjective : Surjective balancedToCone := by
  intro m
  by_cases hm : m.val = 0
  · exact ⟨balancedZero,balancedToCone_at_zero.trans (Subtype.ext hm.symm)⟩
  let mp : matrixConePunctured := ⟨m.val,m.property,hm⟩
  obtain ⟨p,hp⟩ := pairToDetLink_surjective (radialInverse mp).2
  let r : ℝ := (radialInverse mp).1.val
  have hr : 0 < r := (radialInverse mp).1.property
  let a : ℂ := (Real.sqrt r : ℝ)
  have ha : a*a = (r : ℂ) := by
    change (↑(Real.sqrt r) : ℂ) * ↑(Real.sqrt r) = ↑r
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hr.le]
  have hu : rowSquare p.1.val = 1 := p.1.property
  have hv : rowSquare p.2.val = 1 := p.2.property
  let b : BalancedLevel := ⟨scaleRows a (unitPairValues p),by
    change rowSquare (scaleRow a p.1.val) = rowSquare (scaleRow a p.2.val)
    rw [rowSquare_scaleRow,rowSquare_scaleRow,hu,hv]⟩
  refine ⟨b,Subtype.ext ?_⟩
  change outer (scaleRows a (unitPairValues p)).1 (scaleRows a (unitPairValues p)).2 = m.val
  have hprod : outer p.1.val p.2.val = (radialInverse mp).2.val := congrArg Subtype.val hp
  rw [outer_scaleRows,ha]
  change scaleRows (r : ℂ) (outer p.1.val p.2.val) = m.val
  rw [hprod]
  exact congrArg Subtype.val (radialMap_radialInverse mp)

theorem balancedToCone_zero_fiber (p : BalancedLevel) :
    balancedToCone p = coneZero ↔ p = balancedZero := by
  refine ⟨?_,fun hp => hp ▸ balancedToCone_at_zero⟩
  intro hp
  have h : matrixRadius (balancedToCone p).val = 0 := by
    rw [hp]
    simp [coneZero,matrixRadius,frobSquare,rowSquare]
  have h1 : rowSquare p.val.1 = 0 := (balancedToCone_radius p).symm.trans h
  have h2 : rowSquare p.val.2 = 0 := p.property.symm.trans h1
  exact Subtype.ext (Prod.ext ((rowSquare_zero _).mp h1) ((rowSquare_zero _).mp h2))

private def balancedNormalize (p : BalancedLevel) (r : ℝ)
    (hr : 0 < r) (hp : rowSquare p.val.1 = r) : UnitPair := by
  let a : ℂ := (Real.sqrt r : ℝ)
  have ha : Complex.normSq a = r := by
    change Complex.normSq (Real.sqrt r : ℂ) = r
    rw [Complex.normSq_ofReal,Real.mul_self_sqrt hr.le]
  have hq : rowSquare p.val.2 = r := p.property.symm.trans hp
  have h (w : Row) (hw : rowSquare w = r) : rowSquare (scaleRow a⁻¹ w) = 1 := by
    rw [rowSquare_scaleRow,Complex.normSq_inv,ha,hw,inv_mul_cancel₀ (ne_of_gt hr)]
  exact (⟨scaleRow a⁻¹ p.val.1,h _ hp⟩,⟨scaleRow a⁻¹ p.val.2,h _ hq⟩)

theorem balancedToCone_fibers (p q : BalancedLevel) :
    balancedToCone p = balancedToCone q ↔ ∃ z : Circle, z • p = q := by
  constructor
  · intro h
    have hrad : rowSquare p.val.1 = rowSquare q.val.1 := by
      rw [← balancedToCone_radius p,← balancedToCone_radius q,h]
    by_cases hp : rowSquare p.val.1 = 0
    · have h0 (a : BalancedLevel) (ha : rowSquare a.val.1 = 0) : a = balancedZero :=
        Subtype.ext (Prod.ext ((rowSquare_zero _).mp ha)
          ((rowSquare_zero _).mp (a.property.symm.trans ha)))
      exact ⟨1,by rw [one_smul,h0 p hp,h0 q (hrad.symm.trans hp)]⟩
    · let r := rowSquare p.val.1
      have hr : 0 < r := lt_of_le_of_ne (rowSquare_nonneg _) (Ne.symm hp)
      let a : ℂ := (Real.sqrt r : ℝ)
      have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hr))
      let pn := balancedNormalize p r hr rfl
      let qn := balancedNormalize q r hr hrad.symm
      have he : pairToDetLink pn = pairToDetLink qn := by
        apply Subtype.ext
        change outer (scaleRows a⁻¹ p.val).1 (scaleRows a⁻¹ p.val).2 =
          outer (scaleRows a⁻¹ q.val).1 (scaleRows a⁻¹ q.val).2
        rw [outer_scaleRows,outer_scaleRows]
        exact congrArg (scaleRows (a⁻¹*a⁻¹)) (congrArg Subtype.val h)
      obtain ⟨z,hz⟩ := (pairToDetLink_fibers pn qn).mp he
      have hw : phaseRows z (scaleRows a⁻¹ p.val) = scaleRows a⁻¹ q.val :=
        congrArg unitPairValues hz
      have hc := congrArg (scaleRows a) hw
      rw [scaleRows_phaseRows,scaleRows_mul,scaleRows_mul,mul_inv_cancel₀ ha,
        scaleRows_one,scaleRows_one] at hc
      exact ⟨z,Subtype.ext hc⟩
  · rintro ⟨z,rfl⟩
    exact (balancedToCone_invariant z p).symm

#print axioms balancedLevel_closed
#print axioms fullBalancedPhase_continuous
#print axioms balancedToCone_radius
#print axioms balancedToCone_surjective
#print axioms balancedToCone_zero_fiber
#print axioms balancedToCone_fibers
end CannasHarness.Smooth.Ch25Conifold
