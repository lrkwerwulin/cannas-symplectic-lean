import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Algebra.Tower

/-!
# Cannas §12.2, converse on the same real vector space

An already-given complex vector-space structure is allowed only when its real restriction is
the actual specified scalar action. No basis, dimension, auxiliary norm, or change of carrier
enters the converse. The reconstruction agrees as a Module structure, not just up to a new
linear equivalence, and the genuine scalar action is recovered on every complex number.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

namespace CannasHarness.Chapter12ActualComplexModules

universe u
variable (V : Type u) [AddCommGroup V] [Module ℝ V]

/-- Definition 12.1 in literal pointwise form. -/
abbrev ActualJ := {J : V →ₗ[ℝ] V // ∀ v : V, J (J v) = -v}

/-- All actual complex module structures compatible with the given real action. -/
abbrev ActualComplexModule :=
  {m : Module ℂ V // letI := m; IsScalarTower ℝ ℂ V}

variable {V}

/-- The fixed complex structure, viewed in the actual real endomorphism ring. -/
theorem actualJ_square (J : ActualJ V) : J.1 * J.1 = (-1 : Module.End ℝ V) :=
  LinearMap.ext J.2

/-- Genuine action via the complex algebra universal property; no global instance is installed. -/
def actualComplexOfJ (J : ActualJ V) : ActualComplexModule V := by
  let F : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.liftAux J.1 (actualJ_square J)
  let m : Module ℂ V := Module.compHom V F.toRingHom
  letI : Module ℂ V := m
  exact ⟨m, IsScalarTower.of_algebraMap_smul (fun r v => by
    change F (algebraMap ℝ ℂ r) v = r • v
    rw [F.commutes]
    rfl)⟩

/-- The induced action is the original two-real-coordinate formula. -/
theorem actualComplexOfJ_smul (J : ActualJ V) (z : ℂ) (v : V) :
    letI := (actualComplexOfJ J).1
    z • v = z.re • v + z.im • J.1 v := by
  change (Complex.liftAux J.1 (actualJ_square J) z) v = _
  rw [Complex.liftAux_apply]
  rfl

theorem actualComplexOfJ_I (J : ActualJ V) (v : V) :
    letI := (actualComplexOfJ J).1
    Complex.I • v = J.1 v := by
  rw [actualComplexOfJ_smul]
  simp

/-- In any already-given extension of the actual real action, I acts by a real-linear
map. Its square is literally minus the identity on the same carrier. -/
def actualJOfComplex (m : ActualComplexModule V) : ActualJ V := by
  letI : Module ℂ V := m.1
  letI : IsScalarTower ℝ ℂ V := m.2
  have hreal (r : ℝ) (v : V) : (algebraMap ℝ ℂ r) • v = r • v :=
    IsScalarTower.algebraMap_smul ℂ r v
  let J : V →ₗ[ℝ] V :=
    { toFun := fun v => Complex.I • v
      map_add' := fun v w => smul_add Complex.I v w
      map_smul' := fun r v => by
        change Complex.I • (r • v) = r • (Complex.I • v)
        calc
          Complex.I • (r • v) = Complex.I • ((algebraMap ℝ ℂ r) • v) := by rw [hreal]
          _ = (Complex.I * algebraMap ℝ ℂ r) • v := (mul_smul _ _ _).symm
          _ = (algebraMap ℝ ℂ r * Complex.I) • v := by rw [mul_comm]
          _ = (algebraMap ℝ ℂ r) • (Complex.I • v) := mul_smul _ _ _
          _ = r • (Complex.I • v) := hreal _ _ }
  exact ⟨J, fun v => by
    change Complex.I • (Complex.I • v) = -v
    rw [← mul_smul, Complex.I_mul_I, neg_one_smul]⟩

theorem actualJOfComplex_apply (m : ActualComplexModule V) (v : V) :
    letI := m.1
    (actualJOfComplex m).1 v = Complex.I • v := rfl

/-- Every actual extension already had the unique action dictated by multiplication by I. -/
theorem actualComplexModule_smul_formula (m : ActualComplexModule V) (z : ℂ) (v : V) :
    letI := m.1
    z • v = z.re • v + z.im • (actualJOfComplex m).1 v := by
  letI : Module ℂ V := m.1
  letI : IsScalarTower ℝ ℂ V := m.2
  change z • v = z.re • v + z.im • (Complex.I • v)
  calc
    z • v = ((algebraMap ℝ ℂ z.re) + (algebraMap ℝ ℂ z.im) * Complex.I) • v :=
      congrArg (fun a : ℂ => a • v) (Complex.re_add_im z).symm
    _ = (algebraMap ℝ ℂ z.re) • v + (algebraMap ℝ ℂ z.im) • (Complex.I • v) := by
      rw [add_smul, mul_smul]
    _ = _ := by simp only [IsScalarTower.algebraMap_smul]

/-- The entire extension, not merely its underlying real vector space, is determined by I. -/
theorem actualComplexModule_ext_I {m n : ActualComplexModule V}
    (h : ∀ v : V, (letI := m.1; Complex.I • v) = (letI := n.1; Complex.I • v)) :
    m = n := by
  apply Subtype.ext
  apply Module.ext'
  intro z v
  rw [actualComplexModule_smul_formula m, actualComplexModule_smul_formula n]
  rw [actualJOfComplex_apply, actualJOfComplex_apply, h]

theorem actualJ_round_trip (J : ActualJ V) : actualJOfComplex (actualComplexOfJ J) = J := by
  apply Subtype.ext
  ext v
  exact actualComplexOfJ_I J v

theorem actualComplex_round_trip (m : ActualComplexModule V) :
    actualComplexOfJ (actualJOfComplex m) = m := by
  apply actualComplexModule_ext_I
  exact actualComplexOfJ_I (actualJOfComplex m)

/-- Literal equivalence in the original p.68 sentence, in both directions. -/
def actualBookComplexEquiv : ActualJ V ≃ ActualComplexModule V where
  toFun := actualComplexOfJ
  invFun := actualJOfComplex
  left_inv := actualJ_round_trip
  right_inv := actualComplex_round_trip

#print axioms actualJ_square
#print axioms actualComplexOfJ
#print axioms actualComplexOfJ_smul
#print axioms actualComplexOfJ_I
#print axioms actualJOfComplex
#print axioms actualJOfComplex_apply
#print axioms actualComplexModule_smul_formula
#print axioms actualComplexModule_ext_I
#print axioms actualJ_round_trip
#print axioms actualComplex_round_trip
#print axioms actualBookComplexEquiv

end CannasHarness.Chapter12ActualComplexModules
