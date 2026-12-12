import CannasHarness.Chapter28IntegralFrameDual
import CannasHarness.Chapter28AnyActiveBasisExtension
import CannasHarness.Chapter29AffineKernelMomentZero

/-! An actual integral basis extension becomes an actual ORIGINAL-D
real basis using the exact historical full-period normalization.
Thus no actual real-normal-kernel vector can be supported on the
complete active family. No regularity assumption is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter28IntegralFrameDual
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D)
  (h0 : ∀i,(Z0 i).val=R0 i)

include Z0 R0 in
/-- Rank equality is DERIVED from the two actual Z-bases and the
normalized real basis, rather than assumed for a new integral basis. -/
theorem actual_integral_basis_card_real_dimension (B : Basis (Fin n) ℤ Gamma) :
    n=Module.finrank ℝ D := by
  have hB : Module.finrank ℤ Gamma=n := by simpa using Module.finrank_eq_card_basis B
  have hZ : Module.finrank ℤ Gamma=m := by simpa using Module.finrank_eq_card_basis Z0
  have hR : Module.finrank ℝ D=m := by simpa using Module.finrank_eq_card_basis R0
  omega

/-- Reuses the exact prior pure integral-to-real extension theorem. -/
def actualPeriodBasisRealExtension (B : Basis (Fin n) ℤ Gamma) : Basis (Fin n) ℝ D :=
  actualRealBasisFromIntegralBasis Gamma Z0 R0 h0 B
    (actual_integral_basis_card_real_dimension Gamma Z0 R0 B)

theorem actualPeriodBasisRealExtension_value (B : Basis (Fin n) ℤ Gamma) (i : Fin n) :
    actualPeriodBasisRealExtension Gamma Z0 R0 h0 B i=(B i).val :=
  actualRealBasisFromIntegralBasis_value Gamma Z0 R0 h0 B
    (actual_integral_basis_card_real_dimension Gamma Z0 R0 B) i

variable (normal : I→Gamma) (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (s : Finset I) (q : D→L[ℝ]ℝ)
  (A : ActualActiveNormalsBasisExtension (J := Fin n) Gamma normal bounds P s q)

include h0 A in
/-- Actual active normals are R-linearly independent in the ORIGINAL
D, not only Z-linearly independent in an abstract lattice. -/
theorem actual_active_original_normals_real_independent :
    LinearIndependent ℝ (fun i : actualActiveSupportIndices Gamma normal bounds s q ↦ (normal i.val).val) := by
  let B := actualPeriodBasisRealExtension Gamma Z0 R0 h0 A.basis
  have h := B.linearIndependent.comp A.indexEmbedding A.indexEmbedding.injective
  have hfn : (fun i : actualActiveSupportIndices Gamma normal bounds s q ↦ (normal i.val).val)=
      B ∘ A.indexEmbedding := by
    funext i
    rw [A.normal_value]
    exact (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 A.basis (A.indexEmbedding i)).symm
  rw [hfn]
  exact h

include h0 A in
/-- The actual ker F_D has no nonzero vector supported on the complete
active index family. Coordinates are extracted in the actual real
extension of the same original integral basis. -/
theorem actual_active_supported_real_kernel_trivial
    (v : (actualOriginalRealNormalMap Gamma normal s).ker)
    (hAway : ∀i : s,q (normal i.val).val≠bounds i.val→v.val i=0) : v=0 := by
  classical
  let B := actualPeriodBasisRealExtension Gamma Z0 R0 h0 A.basis
  apply Subtype.ext
  funext i
  by_cases hi : q (normal i.val).val=bounds i.val
  · let ai : actualActiveSupportIndices Gamma normal bounds s q :=
      ⟨i.val,(mem_actualActiveSupportIndices Gamma normal bounds s q i.val).mpr ⟨i.property,hi⟩⟩
    have hiN : (normal i.val).val=B (A.indexEmbedding ai) := by
      rw [A.normal_value ai]
      exact (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 A.basis (A.indexEmbedding ai)).symm
    have hExtract : B.coord (A.indexEmbedding ai) (actualOriginalRealNormalMap Gamma normal s v.val)=v.val i := by
      simp only [actualOriginalRealNormalMap,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [hiN]
      · intro k _ hki
        by_cases hk : q (normal k.val).val=bounds k.val
        · let ak : actualActiveSupportIndices Gamma normal bounds s q :=
            ⟨k.val,(mem_actualActiveSupportIndices Gamma normal bounds s q k.val).mpr ⟨k.property,hk⟩⟩
          have hkN : (normal k.val).val=B (A.indexEmbedding ak) := by
            rw [A.normal_value ak]
            exact (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 A.basis (A.indexEmbedding ak)).symm
          have hneq : A.indexEmbedding ak≠A.indexEmbedding ai := by
            intro he
            have hEq := congrArg Subtype.val (A.indexEmbedding.injective he)
            exact hki (Subtype.ext hEq)
          simp [hkN,Basis.coord_apply,hneq]
        · rw [hAway k hk,zero_mul]
      · intro hn
        exact False.elim (hn (Finset.mem_univ i))
    have hv : actualOriginalRealNormalMap Gamma normal s v.val=0 := v.property
    rw [hv,map_zero] at hExtract
    exact hExtract.symm
  · exact hAway i hi

end CannasHarness.Chapter29ActiveRealNormalKernel
