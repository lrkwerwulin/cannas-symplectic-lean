import CannasHarness.Chapter26AlgebraicAlternatingBilinear

/-! The author's real degree-two descriptions on actual alternating bilinear
forms and on the genuine cohomology quotient. The signed cocycle condition and
negative-bracket representatives are not assumptions about an abstract quotient. -/

noncomputable section

namespace CannasHarness.Chapter26AlgebraicCE

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The original signs, with the first bracket argument written first. -/
def signedTriple (B : AlternatingBilinForms 𝔤) (x y z : 𝔤) : ℝ :=
  -B.1 ⁅x,y⁆ z + B.1 ⁅x,z⁆ y - B.1 ⁅y,z⁆ x

def printedTwoCycles (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    Submodule ℝ (AlternatingBilinForms 𝔤) where
  carrier := {B | ∀ x y z, signedTriple B x y z = 0}
  zero_mem' := by simp [signedTriple]
  add_mem' := by
    intro B C hB hC x y z
    change signedTriple (B + C) x y z = 0
    have h : signedTriple (B+C) x y z = signedTriple B x y z + signedTriple C x y z := by
      simp only [signedTriple, Submodule.coe_add, LinearMap.add_apply]
      abel
    rw [h, hB x y z, hC x y z, add_zero]
  smul_mem' := by
    intro r B hB x y z
    change signedTriple (r • B) x y z = 0
    have h : signedTriple (r • B) x y z = r * signedTriple B x y z := by
      simp only [signedTriple, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [h, hB x y z, mul_zero]

theorem two_cycle_iff_printed (c : Cochain 𝔤 2) :
    c ∈ Cycles 𝔤 2 ↔ cochainTwoAlternatingBilin c ∈ printedTwoCycles 𝔤 := by
  change (delta 2 c = 0) ↔ ∀ x y z, signedTriple (cochainTwoAlternatingBilin c) x y z = 0
  constructor
  · intro h x y z
    rw [show signedTriple (cochainTwoAlternatingBilin c) x y z =
      delta 2 c (threeArgs x y z) from (delta_two_printed c x y z).symm, h,
      AlternatingMap.zero_apply]
  · intro h
    apply AlternatingMap.ext
    intro v
    rw [← threeArgs_surjective v, AlternatingMap.zero_apply]
    exact (delta_two_printed c (v 0) (v 1) (v 2)).trans (h (v 0) (v 1) (v 2))

noncomputable def cyclesTwoEquivPrinted :
    Cycles 𝔤 2 ≃ₗ[ℝ] printedTwoCycles 𝔤 :=
  cochainTwoAlternatingBilin.ofSubmodules _ _ (by
    ext B
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact (two_cycle_iff_printed c).mp hc
    · intro h
      refine ⟨cochainTwoAlternatingBilin.symm B, (two_cycle_iff_printed _).mpr ?_, by simp⟩
      simpa using h)

/-- The literal bilinear map (x,y) ↦ −b([x,y]). -/
def negativeBracketBilin (b : Module.Dual ℝ 𝔤) : AlternatingBilinForms 𝔤 :=
  ⟨{
    toFun x :=
      { toFun y := -b ⁅x,y⁆
        map_add' y z := by rw [lie_add, map_add, neg_add]
        map_smul' r y := by rw [lie_smul, map_smul, RingHom.id_apply, smul_neg] }
    map_add' x y := LinearMap.ext fun z => by
      change -b ⁅x+y,z⁆ = -b ⁅x,z⁆ + -b ⁅y,z⁆
      rw [add_lie, map_add, neg_add]
    map_smul' r x := LinearMap.ext fun y => by
      change -b ⁅r • x,y⁆ = r • (-b ⁅x,y⁆)
      rw [smul_lie, map_smul, smul_neg] }, by
    intro x
    change -b ⁅x,x⁆ = 0
    rw [lie_self, map_zero, neg_zero]⟩

@[simp] theorem negativeBracketBilin_apply (b : Module.Dual ℝ 𝔤) (x y : 𝔤) :
    (negativeBracketBilin b).1 x y = -b ⁅x,y⁆ := rfl

theorem negativeBracketBilin_eq_delta (b : Module.Dual ℝ 𝔤) :
    negativeBracketBilin b = cochainTwoAlternatingBilin (delta 1 (cochainOneCovector.symm b)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp [delta_one_printed, oneArg]

/-- Explicit negative-bracket coboundaries as actual elements of the cycle submodule. -/
noncomputable def printedTwoCoboundary : Module.Dual ℝ 𝔤 →ₗ[ℝ] printedTwoCycles 𝔤 where
  toFun b := ⟨negativeBracketBilin b, by
    rw [negativeBracketBilin_eq_delta]
    apply (two_cycle_iff_printed _).mp
    exact original_delta_square 1 _⟩
  map_add' b d := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change -(b ⁅x,y⁆ + d ⁅x,y⁆) = -b ⁅x,y⁆ + -d ⁅x,y⁆
    rw [neg_add]
  map_smul' r b := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change -(r • b ⁅x,y⁆) = r • (-b ⁅x,y⁆)
    rw [smul_neg]

@[simp] theorem printedTwoCoboundary_apply (b : Module.Dual ℝ 𝔤) (x y : 𝔤) :
    (printedTwoCoboundary b).1.1 x y = -b ⁅x,y⁆ := rfl

def printedTwoBoundaries (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    Submodule ℝ (printedTwoCycles 𝔤) := LinearMap.range printedTwoCoboundary

theorem cyclesTwoEquiv_deltaToCycles (b : Cochain 𝔤 1) :
    cyclesTwoEquivPrinted (deltaToCycles 1 b) = printedTwoCoboundary (cochainOneCovector b) := by
  apply Subtype.ext
  change cochainTwoAlternatingBilin (delta 1 b) = negativeBracketBilin (cochainOneCovector b)
  rw [negativeBracketBilin_eq_delta, LinearEquiv.symm_apply_apply]

theorem boundariesTwo_map_printed :
    (Boundaries 𝔤 2).map cyclesTwoEquivPrinted.toLinearMap = printedTwoBoundaries 𝔤 := by
  ext B
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨cochainOneCovector b, (cyclesTwoEquiv_deltaToCycles b).symm⟩
  · rintro ⟨β, rfl⟩
    refine ⟨deltaToCycles 1 (cochainOneCovector.symm β),
      ⟨cochainOneCovector.symm β, rfl⟩, ?_⟩
    change cyclesTwoEquivPrinted (deltaToCycles 1 (cochainOneCovector.symm β)) = _
    rw [cyclesTwoEquiv_deltaToCycles, LinearEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
abbrev PrintedH2 (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] : Type _ :=
  QuotientSupport.Of (R := ℝ) (V := ↥(AlternatingBilinForms 𝔤))
    (printedTwoCycles 𝔤) (printedTwoBoundaries 𝔤)

set_option backward.isDefEq.respectTransparency false in
/-- The actual H² quotient is identically modeled by the printed signed
alternating bilinear cocycles modulo the actual negative-bracket coboundaries. -/
noncomputable def cohomologyTwoEquivPrinted :
    Cohomology 𝔤 2 ≃ₗ[ℝ] PrintedH2 𝔤 :=
  QuotientSupport.mapEquiv (R := ℝ) (V := Cochain 𝔤 2) (W := ↥(AlternatingBilinForms 𝔤))
    (Cycles 𝔤 2) (printedTwoCycles 𝔤) (Boundaries 𝔤 2)
    (printedTwoBoundaries 𝔤) (cyclesTwoEquivPrinted (𝔤 := 𝔤))
    (boundariesTwo_map_printed (𝔤 := 𝔤))

set_option backward.isDefEq.respectTransparency false in
theorem cohomologyTwoEquivPrinted_class (z : Cycles 𝔤 2) :
    cohomologyTwoEquivPrinted (classOf 2 z) =
      QuotientSupport.project (R := ℝ) (V := ↥(AlternatingBilinForms 𝔤))
        (printedTwoCycles 𝔤) (printedTwoBoundaries 𝔤) (cyclesTwoEquivPrinted z) := by
  rw [cohomologyTwoEquivPrinted, classOf, QuotientSupport.mapEquiv_project]

theorem cohomologyTwo_class_eq_zero_iff (z : Cycles 𝔤 2) :
    classOf 2 z = 0 ↔ ∃ b : Module.Dual ℝ 𝔤, ∀ x y, z.1 (twoArgs x y) = -b ⁅x,y⁆ := by
  rw [classOf_succ_eq_zero 1]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨cochainOneCovector c, fun x y => ?_⟩
    rw [← hc, delta_one_printed, cochainOneCovector_apply]
  · rintro ⟨b,hb⟩
    refine ⟨cochainOneCovector.symm b, AlternatingMap.ext fun v => ?_⟩
    rw [← twoArgs_surjective v, delta_one_printed, cochainOneCovector_symm_apply, oneArg]
    exact (hb (v 0) (v 1)).symm

end CannasHarness.Chapter26AlgebraicCE

#print axioms CannasHarness.Chapter26AlgebraicCE.two_cycle_iff_printed
#print axioms CannasHarness.Chapter26AlgebraicCE.negativeBracketBilin_eq_delta
#print axioms CannasHarness.Chapter26AlgebraicCE.boundariesTwo_map_printed
#print axioms CannasHarness.Chapter26AlgebraicCE.cohomologyTwo_class_eq_zero_iff
