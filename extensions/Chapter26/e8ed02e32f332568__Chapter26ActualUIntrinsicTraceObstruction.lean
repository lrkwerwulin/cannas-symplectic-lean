import CannasHarness.Chapter26ActualUIntrinsicTangentBracket
import CannasHarness.Chapter26ActualUCompact
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Literal nonperfectness of the intrinsic tangent of the actual
compact unitary group in positive matrix size. The older matrix-only
obstruction did not install this native group or compute its bracket. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Set Matrix Ch26LieProduct
open scoped Matrix.Norms.Operator ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  actualU_native_lieGroup actualURealSkew_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "Mat" => Matrix n n ℂ
local notation "IU" => 𝓘(ℝ,K)
local notation "𝔲" => GroupLieAlgebra IU G

local instance actualU_native_three : LieGroup IU (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The genuine infinitesimal imaginary scalar in the original group tangent. -/
def uNativeImaginaryIdentity : 𝔲 :=
  (show K from ⟨Complex.I • (1:Mat),by
    change star (Complex.I • (1:Mat)) = -(Complex.I • (1:Mat))
    rw [star_smul,star_one,Complex.star_def,Complex.conj_I,neg_smul]⟩)

theorem uNativeImaginaryIdentity_central (v : 𝔲) :
    (⁅uNativeImaginaryIdentity (n:=n),v⁆ : 𝔲) = 0 := by
  have h := actualU_native_tangent_matches_commutator (uNativeImaginaryIdentity (n:=n)) v
  apply Subtype.ext
  change (show K from (⁅uNativeImaginaryIdentity (n:=n),v⁆ : 𝔲)).val = (0:Mat)
  rw [h]
  change (Complex.I • (1:Mat)) * (show K from v).val -
    (show K from v).val * (Complex.I • (1:Mat)) = 0
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,sub_self]

/-- Trace of the actual tangent derivative in the literal matrix coordinates. -/
def uIntrinsicTrace : 𝔲 →ₗ[ℝ] ℂ :=
  (Matrix.traceLinearMap n ℝ ℂ).comp (uSkewModel n).subtype

theorem uIntrinsicTrace_bracket_zero (v w : 𝔲) : uIntrinsicTrace ⁅v,w⁆ = 0 := by
  change Matrix.trace (show K from (⁅v,w⁆ : 𝔲)).val = 0
  rw [actualU_native_tangent_matches_commutator,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

theorem uIntrinsicTrace_imaginaryIdentity_ne_zero [Nonempty n] :
    uIntrinsicTrace (uNativeImaginaryIdentity (n:=n)) ≠ 0 := by
  change Matrix.trace (Complex.I • (1:Mat)) ≠ 0
  rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  exact mul_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Full verified original positive-size U(n) clause: compact actual
native group, with the span of its actual intrinsic brackets proper. -/
theorem actualU_intrinsic_not_perfect [Nonempty n] : bracketSpan 𝔲 ≠ ⊤ := by
  have hs : bracketSpan 𝔲 ≤ LinearMap.ker uIntrinsicTrace := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    exact uIntrinsicTrace_bracket_zero v w
  intro h
  have hv : uNativeImaginaryIdentity (n:=n) ∈ bracketSpan 𝔲 := by
    rw [h]
    exact Submodule.mem_top
  exact uIntrinsicTrace_imaginaryIdentity_ne_zero (hs hv)

theorem actualU_printed_compact_nonperfect [Nonempty n] :
    CompactSpace G ∧ LieGroup IU ∞ G ∧ bracketSpan 𝔲 ≠ ⊤ :=
  ⟨actualU_group_compactSpace,actualU_native_lieGroup,actualU_intrinsic_not_perfect⟩

#print axioms uNativeImaginaryIdentity_central
#print axioms uIntrinsicTrace_bracket_zero
#print axioms uIntrinsicTrace_imaginaryIdentity_ne_zero
#print axioms actualU_intrinsic_not_perfect
#print axioms actualU_printed_compact_nonperfect

end
end CannasHarness.Smooth.Ch26FullUnitary
