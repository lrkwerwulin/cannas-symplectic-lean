import CannasHarness.Chapter27ActualHaarNormalSpectralSplit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped InnerProductSpace
namespace CannasHarness.Smooth.Ch27HaarNormalSpectrum
open Ch27OriginalSignedSpaces Ch27MetricHessian Ch27MetricCopy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual signed-subspace addition onto the genuine normal space.
The continuous linear map is the original ambient sum, not an
arbitrary chosen abstract dimension equivalence. -/
def actualSignedSum (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB) :
    (negativeHessianSpace g B hB × positiveHessianSpace g B hB) →L[ℝ] N :=
  ((negativeHessianSpace g B hB).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _) +
    (positiveHessianSpace g B hB).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)).codRestrict
      N (fun q => by
        change (q.1 : E) + (q.2 : E) ∈ N
        rw [hN]
        exact Submodule.add_mem_sup q.1.2 q.2.2)

/-- Both inverse laws of the actual signed normal direct sum, proved
using actual spectral signs and the exact signed sum description. -/
def actualSignedSumEquiv (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB) :
    (negativeHessianSpace g B hB × positiveHessianSpace g B hB) ≃L[ℝ] N := by
  let L := actualSignedSum g B hB N hN
  have hI : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero L.toLinearMap).mpr
    intro q hq
    have hz : (q.1 : E) + (q.2 : E) = 0 :=
      congrArg (fun x : N => (x : E)) hq
    have he : (q.1 : E) = -(q.2 : E) := eq_neg_of_add_eq_zero_left hz
    have hneg : (q.1 : E) = 0 := by
      by_contra hu
      have hp : (q.1 : E) ∈ positiveHessianSpace g B hB :=
        he.symm ▸ (positiveHessianSpace g B hB).neg_mem q.2.2
      exact (not_lt_of_gt (positiveHessianSpace_positive g B hB q.1 hp hu))
        (negativeHessianSpace_negative g B hB q.1 q.1.2 hu)
    have hpos : (q.2 : E) = 0 := by simpa only [hneg,zero_add] using hz
    exact Prod.ext (Subtype.ext hneg) (Subtype.ext hpos)
  have hS : Function.Surjective L.toLinearMap := by
    intro x
    have hx : (x : E) ∈ negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB := hN ▸ x.2
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),Subtype.ext he⟩
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv

theorem actualSignedSumEquiv_val (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB)
    (q : negativeHessianSpace g B hB × positiveHessianSpace g B hB) :
    (actualSignedSumEquiv g B hB N hN q : E) = (q.1 : E) + (q.2 : E) := rfl

/-- The genuine signed additional metric is the indicated multiple of
the ORIGINAL Hessian on the true subspace. It lives only on the new
metric-copy type when used as a norm, never changes ambient E. -/
def actualHessianSignMetric (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u) (S : Submodule ℝ E) (a : ℝ)
    (ha : ∀ u : S, u ≠ 0 → 0 < a * B (u : E) (u : E)) : PositiveInnerProduct S :=
  ⟨a • (operatorBilinear B).compl₁₂ S.subtype S.subtype,
    (fun u v => by change a * B (u : E) (v : E) = a * B (v : E) (u : E); rw [hB]),ha⟩

/-- The actual negative half-Hessian, positive on the genuine negative block. -/
def actualNegativeSquareMetric (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u) : PositiveInnerProduct (negativeHessianSpace g B hB) :=
  actualHessianSignMetric B hB _ (-1/2)
    (fun u hu => mul_pos_of_neg_of_neg (by norm_num)
      (negativeHessianSpace_negative g B hB u u.2 (fun h => hu (Subtype.ext h))))

/-- The actual positive half-Hessian, positive on the genuine positive block. -/
def actualPositiveSquareMetric (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u) : PositiveInnerProduct (positiveHessianSpace g B hB) :=
  actualHessianSignMetric B hB _ (1/2)
    (fun u hu => mul_pos (by norm_num)
      (positiveHessianSpace_positive g B hB u u.2 (fun h => hu (Subtype.ext h))))

/-- Actual signed-square coordinates for the ORIGINAL normal space. -/
def actualNormalSignedSquareEquiv (g : PositiveInnerProduct E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB) :
    N ≃L[ℝ] MetricCopy (actualNegativeSquareMetric g B hB) ×
      MetricCopy (actualPositiveSquareMetric g B hB) :=
  (actualSignedSumEquiv g B hB N hN).symm.trans
    ((copyLinearEquiv (actualNegativeSquareMetric g B hB)).symm.toContinuousLinearEquiv.prodCongr
      (copyLinearEquiv (actualPositiveSquareMetric g B hB)).symm.toContinuousLinearEquiv)

theorem actualNormalSignedSquareEquiv_symm_val (g : PositiveInnerProduct E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB)
    (z : MetricCopy (actualNegativeSquareMetric g B hB) ×
      MetricCopy (actualPositiveSquareMetric g B hB)) :
    ((actualNormalSignedSquareEquiv g B hB N hN).symm z : E) =
      (z.1.val : E) + (z.2.val : E) := rfl

/-- The constant quadratic form is literally positive norm-squared
minus negative norm-squared in the actual signed model. There is no
choice or assumption of canonical basis, metric or inertia counts. -/
theorem actual_normal_half_hessian_signed_squares (g : PositiveInnerProduct E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v : E, B u v = B v u)
    (N : Submodule ℝ E) (hN : N = negativeHessianSpace g B hB ⊔ positiveHessianSpace g B hB)
    (z : MetricCopy (actualNegativeSquareMetric g B hB) ×
      MetricCopy (actualPositiveSquareMetric g B hB)) :
    (1/2 : ℝ) * B ((actualNormalSignedSquareEquiv g B hB N hN).symm z : E)
      ((actualNormalSignedSquareEquiv g B hB N hN).symm z : E) = ‖z.2‖^2 - ‖z.1‖^2 := by
  rw [actualNormalSignedSquareEquiv_symm_val,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  change (1/2 : ℝ) * B ((z.1.val : E)+(z.2.val : E)) ((z.1.val : E)+(z.2.val : E)) =
    (1/2 : ℝ) * B (z.2.val : E) (z.2.val : E) - (-1/2 : ℝ) * B (z.1.val : E) (z.1.val : E)
  have hz := actual_signed_spaces_hessian_orthogonal g B hB z.1.val z.2.val
  have hz' : B (z.2.val : E) (z.1.val : E) = 0 := (hB _ _).trans hz
  simp only [map_add,add_apply,hz,hz',add_zero,zero_add]
  ring

#print axioms actualSignedSum
#print axioms actualSignedSumEquiv
#print axioms actualSignedSumEquiv_val
#print axioms actualHessianSignMetric
#print axioms actualNegativeSquareMetric
#print axioms actualPositiveSquareMetric
#print axioms actualNormalSignedSquareEquiv
#print axioms actualNormalSignedSquareEquiv_symm_val
#print axioms actual_normal_half_hessian_signed_squares
end CannasHarness.Smooth.Ch27HaarNormalSpectrum
