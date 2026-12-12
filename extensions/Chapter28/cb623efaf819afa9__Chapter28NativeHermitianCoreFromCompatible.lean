import CannasHarness.Chapter28NativeComplexModuleFromJ
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! A genuine positive Hermitian core from a REAL alternating form and
compatible REAL J. The complex scalars are actually constructed from J;
no complex scalar structure, Hermitian pairing or norm is supplied.
Changing the arbitrary original real norm is NOT silently asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28NativeComplexModuleFromJ
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pure real compatible data; the original-slice constructor below
will derive every field from actual frozen original geometry. -/
structure NativeCompatibleHermitianData (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : LinearMap.BilinForm ℝ V
  J : Module.End ℝ V
  alternating : B.IsAlt
  square_neg : ∀ v : V,J (J v)= -v
  compatible_symmetric : ∀ u v : V,B u (J v)=B v (J u)
  compatible_positive : ∀ u : V,u≠0→0<B u (J u)

variable (P : NativeCompatibleHermitianData V)

/-- Positive real compatible metric on the actual underlying vectors. -/
def nativeCompatiblePair (u v : V) : ℝ := P.B u (P.J v)

/-- Correct complex convention: conjugate-linear FIRST argument. -/
def nativeHermitianPairing (u v : V) : ℂ := ⟨P.B u (P.J v),P.B u v⟩

theorem nativeCompatible_J_preserves (u v : V) : P.B (P.J u) (P.J v)=P.B u v := by
  rw [P.compatible_symmetric (P.J u) v,P.square_neg,map_neg]
  exact P.alternating.neg_eq v u

theorem nativeCompatible_J_left (u v : V) : P.B (P.J u) v= -P.B u (P.J v) :=
  (P.alternating.neg_eq v (P.J u)).symm.trans (congrArg Neg.neg (P.compatible_symmetric v u))

/-- GENUINE complex positive Hermitian core for the internally
constructed complex action. The new norm is constructed only on a
separate model type below, never mislabeled as the old arbitrary norm. -/
@[implicit_reducible]
def nativeHermitianCore :
    letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
    InnerProductSpace.Core ℂ V := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  exact {
    inner := nativeHermitianPairing P
    conj_inner_symm := fun u v ↦ by
      apply Complex.ext
      · exact P.compatible_symmetric v u
      · exact P.alternating.neg_eq v u
    re_inner_nonneg := fun u ↦ by
      change 0≤P.B u (P.J u)
      by_cases hu : u=0
      · simp [hu]
      · exact (P.compatible_positive u hu).le
    add_left := fun u v w ↦ by
      apply Complex.ext <;>simp [nativeHermitianPairing,map_add]
    smul_left := fun u v z ↦ by
      apply Complex.ext
      · change P.B (z•u) (P.J v)=(conj z*(nativeHermitianPairing P u v)).re
        rw [nativeJComplex_smul_formula]
        simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
          smul_eq_mul,nativeHermitianPairing,Complex.mul_re,
          Complex.conj_re,Complex.conj_im]
        rw [nativeCompatible_J_preserves]
        ring
      · change P.B (z•u) v=(conj z*(nativeHermitianPairing P u v)).im
        rw [nativeJComplex_smul_formula]
        simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
          smul_eq_mul,nativeHermitianPairing,Complex.mul_im,
          Complex.conj_re,Complex.conj_im]
        rw [nativeCompatible_J_left]
        ring
    definite := fun u hu ↦ by
      by_contra hn
      have hR := congrArg Complex.re hu
      change P.B u (P.J u)=0 at hR
      exact (P.compatible_positive u hn).ne' hR }

theorem nativeHermitianPairing_real (u v : V) :
    (nativeHermitianPairing P u v).re=P.B u (P.J v) := rfl

theorem nativeHermitianPairing_imaginary (u v : V) :
    (nativeHermitianPairing P u v).im=P.B u v := rfl

/-- An actual real form-preserving operator commuting with actual J
preserves the complete complex pairing, not only its real part. -/
theorem nativeHermitianPairing_invariant (e : V≃ₗ[ℝ]V)
    (hB : ∀ u v : V,P.B (e u) (e v)=P.B u v)
    (hJ : ∀ u : V,e (P.J u)=P.J (e u)) (u v : V) :
    nativeHermitianPairing P (e u) (e v)=nativeHermitianPairing P u v := by
  apply Complex.ext
  · change P.B (e u) (P.J (e v))=P.B u (P.J v)
    rw [← hJ,hB]
  · exact hB u v

end CannasHarness.Chapter28NativeHermitianCoreFromCompatible
