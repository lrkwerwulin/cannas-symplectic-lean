import CannasHarness.Chapter30ActualCanonicalAxisCurvatureRegularity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal normalized exterior of the true reduced tensor. The
paired product is built as a multilinear map, antisymmetrized in the
ordered slots and then bundled as a continuous alternating map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Equiv
open scoped ContDiff Manifold BigOperators

/-- Pair order: the original index of the factor, then its ordered
two arguments. It is fixed before varying the clock. -/
abbrev BookTopPairSlots (n : ℕ) := Fin n × Fin 2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ}
local notation "Slots" => (BookTopPairSlots n)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)

private def pairedRealProduct (A : Fin n → A₂) (v : Slots → E) : ℝ :=
  ∏ i, A i (fun j => v (i,j))

private theorem pairedRealProduct_update [DecidableEq Slots] (A : Fin n → A₂) (v : Slots → E)
    (i : Fin n) (j : Fin 2) (u : E) :
    pairedRealProduct A (Function.update v (i,j) u) =
      A i (Function.update (fun k => v (i,k)) j u) *
        ∏ l ∈ (Finset.univ : Finset (Fin n)).erase i, A l (fun k => v (l,k)) := by
  unfold pairedRealProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h : (fun k => Function.update v (i,j) u (i,k)) = Function.update (fun k => v (i,k)) j u := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · have hh : (i,k) ≠ (i,j) := fun a => hk (congrArg Prod.snd a)
      simp only [Function.update_of_ne hk,Function.update_of_ne hh]
  rw [h]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  apply congrArg (A l)
  funext k
  have hl' := (Finset.mem_erase.mp hl).1
  have hlk : (l,k) ≠ (i,j) := fun hh => hl' (congrArg (fun q : Slots => q.1) hh)
  exact Function.update_of_ne hlk u v

private def pairedRealMultilinear (A : Fin n → A₂) :
    MultilinearMap ℝ (fun _ : Slots => E) ℝ where
  toFun := pairedRealProduct A
  map_update_add' := by
    rintro _ v ⟨i,j⟩ u w
    simp only [pairedRealProduct_update,(A i).map_update_add,add_mul]
  map_update_smul' := by
    rintro _ v ⟨i,j⟩ s u
    simp only [pairedRealProduct_update,(A i).map_update_smul,smul_eq_mul,mul_assoc]

/-- There is no absolute value or clock-dependent sign in the
normalization. This is the wedge-power convention divided by n!.
The factor 2^n accounts for the two ordered slots in each factor. -/
def bookTopNormalizingFactor (n : ℕ) : ℝ := ((2:ℝ)^n * (Nat.factorial n : ℝ))⁻¹

/-- Real value of the actual integer permutation sign. -/
def bookTopPermutationWeight (σ : Equiv.Perm Slots) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem pairedRealAlternatization_apply (A : Fin n → A₂) (v : Slots → E) :
    (pairedRealMultilinear A).alternatization v =
      ∑ σ : Equiv.Perm Slots, bookTopPermutationWeight σ *
        ∏ i, A i (fun j => v (σ (i,j))) := by
  rw [MultilinearMap.alternatization_apply]
  apply Finset.sum_congr rfl
  intro σ _
  change Equiv.Perm.sign σ • (∏ i, A i (fun j => v (σ (i,j)))) = _
  rw [Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]
  rfl

private theorem pairedRealAlternatization_continuous (A : Fin n → A₂) :
    Continuous (fun v : Slots → E => (pairedRealMultilinear A).alternatization v) := by
  simp_rw [pairedRealAlternatization_apply]
  apply continuous_finsetSum _ _
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd _ _
  intro i _
  exact (A i).cont.comp (continuous_pi fun j => continuous_apply (σ (i,j)))

/-- The true continuous alternating exterior of the ordered list of
two-forms, normalized in degree 2n. For equal factors this is the
paired normalized top exterior, with sign retained. -/
def bookActualMixedNormalizedTopExterior (A : Fin n → A₂) :
    E [⋀^Slots]→L[ℝ] ℝ := by
  let a := (pairedRealMultilinear A).alternatization
  have h := a.exists_bound_of_continuous (pairedRealAlternatization_continuous A)
  exact bookTopNormalizingFactor n • a.mkContinuous (Classical.choose h) (Classical.choose_spec h).2

theorem book_actual_mixed_normalized_top_exterior_apply (A : Fin n → A₂) (v : Slots → E) :
    bookActualMixedNormalizedTopExterior A v = bookTopNormalizingFactor n *
      ∑ σ : Equiv.Perm Slots, bookTopPermutationWeight σ *
        ∏ i, A i (fun j => v (σ (i,j))) := by
  change bookTopNormalizingFactor n * (pairedRealMultilinear A).alternatization v = _
  rw [pairedRealAlternatization_apply]

/-- All tangent slots use the same literal linear map. There is no
determinant absolute value, change of frame, or replacement orientation. -/
theorem book_actual_mixed_normalized_top_exterior_pullback
    (A : Fin n → F [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    bookActualMixedNormalizedTopExterior (fun i => (A i).compContinuousLinearMap L) =
      (bookActualMixedNormalizedTopExterior A).compContinuousLinearMap L := by
  apply ContinuousAlternatingMap.ext
  intro v
  change bookActualMixedNormalizedTopExterior (fun i => (A i).compContinuousLinearMap L) v =
    bookActualMixedNormalizedTopExterior A (L ∘ v)
  simp only [book_actual_mixed_normalized_top_exterior_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def]

end Cannas.ActualBookNearbyFree
