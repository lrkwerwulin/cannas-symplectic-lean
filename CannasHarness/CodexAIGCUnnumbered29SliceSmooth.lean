import CannasHarness.CodexAIGCUnnumbered29SliceCoordinates
import CannasHarness.CodexAIGCUnnumbered29VertexRadius

/-! Actual positive-real slice padding is smooth and pulls back the
coordinate two-form on the ambient vector space. -/

set_option autoImplicit false
noncomputable section
open Set CannasHarness.Smooth
open scoped ContDiff BigOperators
namespace CannasHarness.Delzant
variable {n d : ℕ}

private def ch29RangeEquiv (face : Fin n ↪ Fin d) : Fin n ≃ {i : Fin d // i ∈ range face} :=
  Equiv.ofInjective face face.injective

private theorem ch29RangeEquiv_apply (face : Fin n ↪ Fin d) (i : Fin n) :
    ((ch29RangeEquiv face i : range face) : Fin d) = face i := rfl

private def ch29Reindex (face : Fin n ↪ Fin d) :
    (Fin n → ℂ) →L[ℝ] ({i : Fin d // i ∈ range face} → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (ch29RangeEquiv face |>.symm i)

private def ch29RadiusDual (v : Fin d → Fin n → ℤ) (j : Fin d) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, (v j i : ℝ) • ContinuousLinearMap.proj i

private theorem ch29RadiusDual_apply (v : Fin d → Fin n → ℤ) (j : Fin d) (x : Fin n → ℝ) :
    ch29RadiusDual v j x = dualProjection v x j := by
  simp [ch29RadiusDual, dualProjection, mul_comm]

private def ch29RadiusSolve (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i) :
    ({i : Fin d // i ∈ range face} → ℝ) →L[ℝ] (Fin n → ℝ) :=
  let e := LinearEquiv.ofBijective _ (ch29VertexNormalPairing_bijective v face b hb)
  let L : ({i : Fin d // i ∈ range face} → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    e.symm.toLinearMap.comp (LinearMap.pi (fun i ↦ LinearMap.proj (ch29RangeEquiv face i)))
  ⟨L, L.continuous_of_finiteDimensional⟩

private theorem ch29RadiusSolve_retained (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (w : Fin n → ℂ) :
    ch29RadiusSolve v face b hb (delzantRetainedMoment (· ∈ range face) bounds (ch29Reindex face w)) =
      ch29SliceMomentPoint v bounds face b hb w := by
  apply (ch29VertexNormalPairing_bijective v face b hb).1
  let e := LinearEquiv.ofBijective _ (ch29VertexNormalPairing_bijective v face b hb)
  change e (e.symm (fun i ↦ delzantRetainedMoment (· ∈ range face) bounds
    (ch29Reindex face w) (ch29RangeEquiv face i))) = _
  rw [e.apply_symm_apply]
  funext i
  change _ = dualProjection v (ch29SliceMomentPoint v bounds face b hb w) (face i)
  rw [ch29SliceMomentPoint_spec]
  simp only [delzantRetainedMoment, ch29RangeEquiv_apply, ch29Reindex, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, Equiv.symm_apply_apply, Complex.normSq_eq_norm_sq]

/-- For the actual selected vertex solver, the generic radius padding is
exactly the previously verified zero-level fill. Its domain is the actual
strict-slack retained-coordinate domain. -/
theorem ch29FillSlice_smoothOn_and_pullback (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) :
    ContDiffOn ℝ ∞ (ch29FillSlice v bounds face b hb)
      (ch29SliceCoordinateDomain v bounds face b hb) ∧
    ∀ w ∈ ch29SliceCoordinateDomain v bounds face b hb,
      (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap
        (fderiv ℝ (ch29FillSlice v bounds face b hb) w) =
      delzantCoordinateStdForm (Fin n) := by
  classical
  let I : Fin d → Prop := (· ∈ range face)
  letI : Fintype {i : Fin d // I i} := Subtype.fintype I
  let solve := ch29RadiusSolve v face b hb
  let dual := ch29RadiusDual v
  let R := ch29Reindex face
  let P := delzantRealPadding I (delzantVertexRadius I bounds solve dual)
  let D := delzantVertexRadiusDomain I bounds solve dual
  have harg (w : Fin n → ℂ) (j : {j : Fin d // ¬ I j}) :
      delzantVertexSquaredRadius I bounds solve dual j (R w) =
        (bounds j - dualProjection v (ch29SliceMomentPoint v bounds face b hb w) j) / Real.pi := by
    have HH := ch29RadiusSolve_retained v bounds face b hb w
    change ch29RadiusSolve v face b hb (delzantRetainedMoment I bounds (ch29Reindex face w)) = _ at HH
    simp only [delzantVertexSquaredRadius, solve, R, dual, HH, ch29RadiusDual_apply]
  have hD : MapsTo R (ch29SliceCoordinateDomain v bounds face b hb) D := by
    intro w hw j
    rw [harg]
    exact div_pos (sub_pos.mpr (hw j j.2)) Real.pi_pos
  have he : ch29FillSlice v bounds face b hb = P ∘ R := by
    funext w j
    change ch29FillSlice v bounds face b hb w j = P (R w) j
    by_cases hj : I j
    · obtain ⟨i,rfl⟩ := hj
      rw [ch29FillSlice_retained]
      have hi : I (face i) := ⟨i,rfl⟩
      simp only [P, delzantRealPadding, dif_pos hi, R, ch29Reindex,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      have eq : (⟨face i, hi⟩ : range face) = ch29RangeEquiv face i := Subtype.ext rfl
      rw [eq, Equiv.symm_apply_apply]
    · have hj' : j ∉ range face := hj
      simp only [ch29FillSlice, dif_neg hj', P, delzantRealPadding, dif_neg hj,
        delzantVertexRadius, harg]
  have hP := delzantVertexPadding_smoothOn_and_pullback I bounds solve dual
  refine ⟨he ▸ ?_, ?_⟩
  · exact hP.1.comp R.contDiff.contDiffOn hD
  · intro w hw
    rw [he]
    have hPD : DifferentiableAt ℝ P (R w) :=
      ((hP.1 _ (hD hw)).contDiffAt
        ((delzantVertexRadiusDomain_isOpen I bounds solve dual).mem_nhds (hD hw))).differentiableAt (by simp)
    rw [fderiv_comp w hPD R.differentiableAt, R.fderiv]
    ext x
    change delzantCoordinateStdForm (Fin d) (fun i ↦ fderiv ℝ P (R w) (R (x i))) = _
    have h := congrArg (fun F ↦ F (fun i ↦ R (x i))) (hP.2 _ (hD hw))
    change delzantCoordinateStdForm (Fin d) (fun i ↦ fderiv ℝ P (R w) (R (x i))) =
      delzantCoordinateStdForm {j : Fin d // I j} (fun i ↦ R (x i)) at h
    rw [h]
    rw [delzantCoordinateStdForm_apply, delzantCoordinateStdForm_apply]
    exact (ch29RangeEquiv face |>.symm).sum_comp
      (fun i ↦ (x 0 i).re * (x 1 i).im - (x 0 i).im * (x 1 i).re)

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29FillSlice_smoothOn_and_pullback
