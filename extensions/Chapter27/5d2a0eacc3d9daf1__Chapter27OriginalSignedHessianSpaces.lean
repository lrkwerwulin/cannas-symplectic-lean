import CannasHarness.Chapter27ActualSignedSpectralSpaces
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Module Module.End
open scoped InnerProductSpace
namespace CannasHarness.Smooth.Ch27OriginalSignedSpaces
open Ch27MetricCopy Ch27MetricHessian Ch27SignedSpectrum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Genuine native negative spectral space of g-sharp H, transported
back to the ORIGINAL E by the actual metric-copy linear identification. -/
def negativeHessianSpace (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) : Submodule ℝ E :=
  (negativeSpace (metricCopyHessian g H) (metricCopyHessian_isSymmetric g H hH)).map
    (copyLinearEquiv g).toLinearMap

/-- Genuine positive spectral space of the SAME actual metric-Hessian. -/
def positiveHessianSpace (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) : Submodule ℝ E :=
  (positiveSpace (metricCopyHessian g H) (metricCopyHessian_isSymmetric g H hH)).map
    (copyLinearEquiv g).toLinearMap

theorem negativeHessianSpace_canonical (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) :
    negativeHessianSpace g H hH =
      (⨆ r : {r : ℝ // r < 0}, Module.End.eigenspace (metricCopyHessian g H) r.val).map
        (copyLinearEquiv g).toLinearMap :=
  congrArg (fun S : Submodule ℝ (MetricCopy g) => S.map (copyLinearEquiv g).toLinearMap)
    (negativeSpace_eq_iSup (metricCopyHessian g H) (metricCopyHessian_isSymmetric g H hH))

theorem positiveHessianSpace_canonical (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) :
    positiveHessianSpace g H hH =
      (⨆ r : {r : ℝ // 0 < r}, Module.End.eigenspace (metricCopyHessian g H) r.val).map
        (copyLinearEquiv g).toLinearMap :=
  congrArg (fun S : Submodule ℝ (MetricCopy g) => S.map (copyLinearEquiv g).toLinearMap)
    (positiveSpace_eq_iSup (metricCopyHessian g H) (metricCopyHessian_isSymmetric g H hH))

/-- Exact conjugacy identifies every actual metric-copy eigenspace with
that of the ACTUAL original g-sharp Hessian endomorphism on E. -/
theorem metricCopy_eigenspace_map (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ) :
    (Module.End.eigenspace (metricCopyHessian g H) r).map (copyLinearEquiv g).toLinearMap =
      Module.End.eigenspace (actualMetricHessian g H) r := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := hx
    have hzx' : (copyLinearEquiv g) z = x := hzx
    have he : actualMetricHessian g H ((copyLinearEquiv g) z) = r • ((copyLinearEquiv g) z) :=
      (metricCopyHessian_val g H z).symm.trans
        ((congrArg (copyLinearEquiv g) (Module.End.mem_eigenspace_iff.mp hz)).trans
          ((copyLinearEquiv g).map_smul r z))
    rw [Module.End.mem_eigenspace_iff]
    exact (congrArg (actualMetricHessian g H) hzx').symm.trans
      (he.trans (congrArg (fun v : E => r • v) hzx'))
  · intro x hx
    refine ⟨(copyLinearEquiv g).symm x,?_,(copyLinearEquiv g).apply_symm_apply x⟩
    rw [Module.End.mem_eigenspace_iff] at hx
    apply (Module.End.mem_eigenspace_iff (f := metricCopyHessian g H) (μ := r)).mpr
    apply (copyLinearEquiv g).injective
    rw [metricCopyHessian_val,map_smul,(copyLinearEquiv g).apply_symm_apply]
    exact hx

theorem negativeHessianSpace_original_eigenspaces (g : PositiveInnerProduct E)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ u v, H u v = H v u) :
    negativeHessianSpace g H hH =
      ⨆ r : {r : ℝ // r < 0}, Module.End.eigenspace (actualMetricHessian g H) r.val := by
  rw [negativeHessianSpace_canonical,Submodule.map_iSup]
  apply iSup_congr
  intro r
  exact metricCopy_eigenspace_map g H r.val

theorem positiveHessianSpace_original_eigenspaces (g : PositiveInnerProduct E)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ u v, H u v = H v u) :
    positiveHessianSpace g H hH =
      ⨆ r : {r : ℝ // 0 < r}, Module.End.eigenspace (actualMetricHessian g H) r.val := by
  rw [positiveHessianSpace_canonical,Submodule.map_iSup]
  apply iSup_congr
  intro r
  exact metricCopy_eigenspace_map g H r.val

/-- Native actual H-negativity of the actual original negative spectral
space is PROVED via the genuine spectral theorem and exact g-sharp pairing. -/
theorem negativeHessianSpace_negative (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) (x : E)
    (hx : x ∈ negativeHessianSpace g H hH) (hne : x ≠ 0) : H x x < 0 := by
  obtain ⟨z,hz,hzx⟩ := hx
  have hzx' : (copyLinearEquiv g) z = x := hzx
  have hzNe : z ≠ 0 := fun he => hne (hzx.symm.trans
    ((congrArg (copyLinearEquiv g) he).trans (copyLinearEquiv g).map_zero))
  have h := negativeSpace_negative (metricCopyHessian g H) (metricCopyHessian_isSymmetric g H hH) z hz hzNe
  rw [metricCopyHessian_pairing] at h
  change H ((copyLinearEquiv g) z) ((copyLinearEquiv g) z) < 0 at h
  simpa only [hzx'] using h

theorem positiveHessianSpace_positive (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) (x : E)
    (hx : x ∈ positiveHessianSpace g H hH) (hne : x ≠ 0) : 0 < H x x := by
  obtain ⟨z,hz,hzx⟩ := hx
  have hzx' : (copyLinearEquiv g) z = x := hzx
  have hzNe : z ≠ 0 := fun he => hne (hzx.symm.trans
    ((congrArg (copyLinearEquiv g) he).trans (copyLinearEquiv g).map_zero))
  have h := positiveSpace_positive (metricCopyHessian g H) (metricCopyHessian_isSymmetric g H hH) z hz hzNe
  rw [metricCopyHessian_pairing] at h
  change 0 < H ((copyLinearEquiv g) z) ((copyLinearEquiv g) z) at h
  simpa only [hzx'] using h

/-- Exact conjugation of an actual original endomorphism, with no
changed native structures on E. -/
def copyEndomorphism (g : PositiveInnerProduct E) (A : E →ₗ[ℝ] E) : MetricCopy g →ₗ[ℝ] MetricCopy g :=
  (copyLinearEquiv g).symm.toLinearMap.comp (A.comp (copyLinearEquiv g).toLinearMap)

omit [FiniteDimensional ℝ E] in
theorem copyEndomorphism_val (g : PositiveInnerProduct E) (A : E →ₗ[ℝ] E) (z : MetricCopy g) :
    (copyLinearEquiv g) (copyEndomorphism g A z) = A ((copyLinearEquiv g) z) :=
  (copyLinearEquiv g).apply_symm_apply _

theorem copyEndomorphism_commutes (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (A : E →ₗ[ℝ] E)
    (hComm : ∀ x : E, actualMetricHessian g H (A x) = A (actualMetricHessian g H x))
    (z : MetricCopy g) :
    metricCopyHessian g H (copyEndomorphism g A z) = copyEndomorphism g A (metricCopyHessian g H z) := by
  apply (copyLinearEquiv g).injective
  rw [metricCopyHessian_val,copyEndomorphism_val,hComm,
    copyEndomorphism_val,metricCopyHessian_val]

/-- Actual commuting original endomorphisms preserve the genuine
original negative spectral space, not merely a supplied finite block. -/
theorem negativeHessianSpace_mapsTo (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) (A : E →ₗ[ℝ] E)
    (hComm : ∀ x : E, actualMetricHessian g H (A x) = A (actualMetricHessian g H x)) :
    MapsTo A (negativeHessianSpace g H hH) (negativeHessianSpace g H hH) := by
  intro x hx
  obtain ⟨z,hz,hzx⟩ := hx
  refine ⟨copyEndomorphism g A z,?_,?_⟩
  · exact negativeSpace_mapsTo_of_commute (metricCopyHessian g H)
      (metricCopyHessian_isSymmetric g H hH) (copyEndomorphism g A)
      (copyEndomorphism_commutes g H A hComm) hz
  · exact (copyEndomorphism_val g A z).trans (congrArg A hzx)

theorem positiveHessianSpace_mapsTo (g : PositiveInnerProduct E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (hH : ∀ u v, H u v = H v u) (A : E →ₗ[ℝ] E)
    (hComm : ∀ x : E, actualMetricHessian g H (A x) = A (actualMetricHessian g H x)) :
    MapsTo A (positiveHessianSpace g H hH) (positiveHessianSpace g H hH) := by
  intro x hx
  obtain ⟨z,hz,hzx⟩ := hx
  refine ⟨copyEndomorphism g A z,?_,?_⟩
  · exact positiveSpace_mapsTo_of_commute (metricCopyHessian g H)
      (metricCopyHessian_isSymmetric g H hH) (copyEndomorphism g A)
      (copyEndomorphism_commutes g H A hComm) hz
  · exact (copyEndomorphism_val g A z).trans (congrArg A hzx)

#print axioms negativeHessianSpace
#print axioms positiveHessianSpace
#print axioms negativeHessianSpace_canonical
#print axioms positiveHessianSpace_canonical
#print axioms metricCopy_eigenspace_map
#print axioms negativeHessianSpace_original_eigenspaces
#print axioms positiveHessianSpace_original_eigenspaces
#print axioms negativeHessianSpace_negative
#print axioms positiveHessianSpace_positive
#print axioms copyEndomorphism
#print axioms copyEndomorphism_val
#print axioms copyEndomorphism_commutes
#print axioms negativeHessianSpace_mapsTo
#print axioms positiveHessianSpace_mapsTo
end CannasHarness.Smooth.Ch27OriginalSignedSpaces
