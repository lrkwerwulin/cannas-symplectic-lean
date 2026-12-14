import CannasHarness.Chapter24ActualSO3NativeShiftRegular

/-! Cannas da Silva §24.4 (printed p. 150; PDF p. 158:b002).
The literal SO(3) stabilizer on the nonzero-angular-momentum locus,
and the restriction to the actual shifted zero level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 95000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftFree

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3CoadjointOrbitAction Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular

/-- The actual fixed-frame test uses the two physical Riesz vectors and
their original, oriented book cross product as its columns. -/
private def angularFrame (a b : Position) : Mat :=
  fun i j => ![a i,b i,bookCross a b i] j

private theorem angularFrame_det (a b : Position) :
    (angularFrame a b).det = inner ℝ (bookCross a b) (bookCross a b) := by
  rw [Matrix.det_fin_three]
  simp only [angularFrame,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    Fin.sum_univ_three,bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

private theorem rotationFixedColumn (g : G) (a : Position)
    (h : rotationCLM g a = a) (i : Fin 3) :
    (g.val *ᵥ a.ofLp) i = a i := by
  have ha := congrArg (fun v : Position => v i) h
  change (g.val *ᵥ a.ofLp) i = a i at ha
  exact ha

/-- The two actual physical columns determine an original SO(3) element
when their book cross product is nonzero; orientation forces the third. -/
theorem rotation_fix_noncrosszero_pair_eq_one
    (g : G) (a b : Position) (hn : bookCross a b ≠ 0)
    (ha : rotationCLM g a = a) (hb : rotationCLM g b = b) : g = 1 := by
  have hc : rotationCLM g (bookCross a b) = bookCross a b := by
    rw [← bookCross_rotation,ha,hb]
  have hU : IsUnit (angularFrame a b) := by
    apply (Matrix.isUnit_iff_isUnit_det (angularFrame a b)).mpr
    rw [angularFrame_det]
    exact isUnit_iff_ne_zero.mpr (inner_self_ne_zero.mpr hn)
  have hm : g.val * angularFrame a b = angularFrame a b := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases j
    · exact rotationFixedColumn g a ha i
    · exact rotationFixedColumn g b hb i
    · exact rotationFixedColumn g (bookCross a b) hc i
  apply Subtype.ext
  change g.val = (1 : Mat)
  apply hU.mul_right_cancel
  rw [one_mul]
  exact hm

/-- Freeness for the actual cotangent action at every genuine nonzero
angular moment, using the verified physical Riesz identification. -/
theorem nativeCotangentRotation_nonzero_angular_fixed_eq_one
    (g : G) (q : NativeCotangent) (hn : actualNativeAngularMomentum q ≠ 0)
    (h : nativeCotangentRotation g q = q) : g = 1 := by
  let p : Phase := phaseRieszEquiv.symm q
  have hq : phaseRieszPack p = q := phaseRieszEquiv.apply_symm_apply q
  have hfix : nativeCotangentRotation g (phaseRieszPack p) = phaseRieszPack p := by
    rw [hq,h]
  rw [nativeCotangentRotation_Riesz_square] at hfix
  have hpfix : (rotationCLM g p.1,rotationCLM g p.2) = p :=
    phaseRieszEquiv.injective hfix
  change bookCross p.1 p.2 ≠ 0 at hn
  exact rotation_fix_noncrosszero_pair_eq_one g p.1 p.2 hn
    (congrArg (fun t : Phase => t.1) hpfix) (congrArg (fun t : Phase => t.2) hpfix)

variable {x : Position}

/-- Freeness at all points of the actual shifted zero level over a nonzero
orbit. Neither freeness of an abstract action nor regularity is assumed. -/
theorem actualNativeShiftAction_zero_fixed_eq_one
    (hx : x ≠ 0) (g : G) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) (hfix : actualNativeShiftAction g z = z) : g = 1 := by
  have hR := actualAngularRadiusSquare_pos_of_shift_zero hx z.1 z.2 hz
  have hn : actualNativeAngularMomentum z.1 ≠ 0 := by
    intro h
    simp [actualAngularRadiusSquare,h] at hR
  exact nativeCotangentRotation_nonzero_angular_fixed_eq_one g z.1 hn
    (congrArg (fun p : ActualShiftSpace x => p.1) hfix)

abbrev ActualShiftedZero (x : Position) := {z : ActualShiftSpace x // actualNativeShiftMoment z = 0}

private theorem shiftAction_zero_value (g : G) (z : ActualShiftedZero x) :
    actualNativeShiftMoment (actualNativeShiftAction g z.val) = 0 := by
  rw [actualNativeShiftMoment_equivariant,z.property]
  apply ContinuousLinearMap.ext
  intro B
  rfl

private theorem nativeShiftAction_one (z : ActualShiftSpace x) :
    actualNativeShiftAction (1 : G) z = z := by
  letI := actualOrbitMulAction x
  refine Prod.ext (nativeCotangentRotation_one z.1) ?_
  change (1 : G) • z.2 = z.2
  exact one_smul G z.2

private theorem nativeShiftAction_mul (g h : G) (z : ActualShiftSpace x) :
    actualNativeShiftAction (g*h) z =
      actualNativeShiftAction g (actualNativeShiftAction h z) := by
  letI := actualOrbitMulAction x
  refine Prod.ext (nativeCotangentRotation_mul g h z.1) ?_
  change (g*h) • z.2 = g • (h • z.2)
  exact mul_smul g h z.2

/-- Restrict the genuine diagonal action to the actual original zero subtype.
This is a stock group action on that literal carrier, not a quotient. -/
@[reducible] def actualShiftedZeroMulAction (x : Position) : MulAction G (ActualShiftedZero x) where
  smul g z := ⟨actualNativeShiftAction g z.val,shiftAction_zero_value g z⟩
  one_smul z := Subtype.ext (nativeShiftAction_one z.val)
  mul_smul g h z := Subtype.ext (nativeShiftAction_mul g h z.val)

theorem actualShiftedZero_fixed_iff_one (hx : x ≠ 0) (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    g • z = z ↔ g = 1 := by
  letI := actualShiftedZeroMulAction x
  constructor
  · intro h
    exact actualNativeShiftAction_zero_fixed_eq_one hx g z.val z.property
      (congrArg (fun p : ActualShiftedZero x => p.val) h)
  · rintro rfl
    exact one_smul G z

theorem actualShiftedZero_orbitMap_injective (hx : x ≠ 0) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    Injective (fun g : G => g • z) := by
  letI := actualShiftedZeroMulAction x
  intro g h he
  change g • z = h • z at he
  have hF : (h⁻¹*g) • z = z := by
    rw [mul_smul,he,inv_smul_smul]
  have hOne := (actualShiftedZero_fixed_iff_one hx (h⁻¹*g) z).mp hF
  have hEq := congrArg (fun k : G => h*k) hOne
  simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_one] using hEq

#print axioms rotation_fix_noncrosszero_pair_eq_one
#print axioms nativeCotangentRotation_nonzero_angular_fixed_eq_one
#print axioms actualNativeShiftAction_zero_fixed_eq_one
#print axioms actualShiftedZeroMulAction
#print axioms actualShiftedZero_fixed_iff_one
#print axioms actualShiftedZero_orbitMap_injective

end CannasHarness.Chapter24ActualSO3NativeShiftFree
