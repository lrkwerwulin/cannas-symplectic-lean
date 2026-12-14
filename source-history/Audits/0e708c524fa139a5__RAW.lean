import CannasHarness.Chapter30ActualMovingKernelSmoothChart

namespace Cannas.ActualMovingKernel.RawAudit

open Set
open scoped Ring

section LiteralInterface

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (P : X → E →L[ℝ] E) (U : Set X) (a : X)
  (hU : IsOpen U) (ha : a ∈ U) (hs : ContDiffOn ℝ ⊤ P U)
  (idem : ∀ x ∈ U, P x * P x = P x)

example : IsOpen (U ∩ {x | IsUnit (P x * P a + (1 - P x) * (1 - P a))}) :=
  kernelWindow_isOpen P U a hU (kernelTransport_contDiffOn P U a hs).continuousOn

example : a ∈ U ∩ {x | IsUnit (P x * P a + (1 - P x) * (1 - P a))} :=
  kernelWindow_center P U a ha (idem a ha)

example :
    ContDiffOn ℝ ⊤ (fun w : X × E =>
      (w.1, (P w.1 * P a + (1 - P w.1) * (1 - P a)) w.2))
      (Prod.fst ⁻¹' (U ∩ {x | IsUnit (P x * P a + (1 - P x) * (1 - P a))})) :=
  kernelAmbientForward_contDiffOn P U a hs

example :
    ContDiffOn ℝ ⊤ (fun w : X × E =>
      (w.1, (P w.1 * P a + (1 - P w.1) * (1 - P a))⁻¹ʳ w.2))
      (Prod.fst ⁻¹' (U ∩ {x | IsUnit (P x * P a + (1 - P x) * (1 - P a))})) :=
  kernelAmbientInverse_contDiffOn P U a hs

noncomputable example :
    ({x : X // x ∈ U ∩ {z | IsUnit (P z * P a + (1 - P z) * (1 - P a))}} × (P a).ker) ≃ₜ
      {w : X × E // w.1 ∈ U ∩ {x | IsUnit (P x * P a + (1 - P x) * (1 - P a))} ∧
        P w.1 w.2 = 0} :=
  kernelChart P U a hs ha idem

end LiteralInterface

section GenuinelyMovingShear

private abbrev V := ℝ × ℝ

private noncomputable def A : V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

private noncomputable def N : V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

private noncomputable def P (x : ℝ) : V →L[ℝ] V :=
  A + x • N

private theorem P_apply (x : ℝ) (v : V) :
    P x v = (v.1 + x * v.2, 0) := by
  simp [P, A, N, smul_eq_mul]

private theorem P_idem (x : ℝ) : P x * P x = P x := by
  apply ContinuousLinearMap.ext
  intro v
  change P x (P x v) = P x v
  simp [P_apply]

private theorem P_smooth : ContDiff ℝ ⊤ P :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem P_transport (x : ℝ) (v : V) :
    kernelTransport P 0 x v = (v.1 - x * v.2, v.2) := by
  unfold kernelTransport projectionTransport
  change P x (P 0 v) + (v - P 0 v - P x (v - P 0 v)) = _
  rcases v with ⟨v₁, v₂⟩
  simp [P_apply, sub_eq_add_neg]

private noncomputable def inverseShear (x : ℝ) : V →L[ℝ] V :=
  1 + x • N

private theorem inverseShear_apply (x : ℝ) (v : V) :
    inverseShear x v = (v.1 + x * v.2, v.2) := by
  rcases v with ⟨v₁, v₂⟩
  simp [inverseShear, N, smul_eq_mul]

private theorem P_unit (x : ℝ) : IsUnit (kernelTransport P 0 x) := by
  refine ⟨⟨kernelTransport P 0 x, inverseShear x, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext
    intro v
    change kernelTransport P 0 x (inverseShear x v) = v
    simp [P_transport, inverseShear_apply]
  · apply ContinuousLinearMap.ext
    intro v
    change inverseShear x (kernelTransport P 0 x v) = v
    simp [P_transport, inverseShear_apply]

private theorem P_inv_eval (x : ℝ) (v : V) :
    (kernelTransport P 0 x)⁻¹ʳ v = (v.1 + x * v.2, v.2) := by
  have h := operator_inverse_apply_apply (kernelTransport P 0 x) (P_unit x)
    (inverseShear x v)
  rw [inverseShear_apply] at h
  simpa [P_transport] using h

private noncomputable def actual := kernelChart P Set.univ 0 P_smooth.contDiffOn
  (mem_univ 0) (fun x _ => P_idem x)

private def base (t : ℝ) : kernelWindow P Set.univ 0 :=
  ⟨t, ⟨mem_univ t, P_unit t⟩⟩

private def ref (y : ℝ) : (P 0).ker :=
  ⟨(0, y), by change P 0 (0,y) = 0; simp [P_apply]⟩

example (t y : ℝ) : (actual (base t, ref y)).1 = (t, (- (t * y), y)) := by
  change (t, kernelTransport P 0 t (0,y)) = _
  simp [P_transport]

example (t y : ℝ) :
    ((actual.symm
      ⟨(t, (- (t * y), y)), (base t).2, by simp [P_apply]⟩).2 : V) = (0,y) := by
  change (kernelTransport P 0 t)⁻¹ʳ (- (t * y), y) = _
  simp [P_inv_eval]

example : P 1 (0, 1) ≠ 0 := by
  intro h
  have h' := congrArg Prod.fst h
  simp [P_apply] at h'

end GenuinelyMovingShear

#print axioms projectionTransport_self
#print axioms projectionTransport_intertwines
#print axioms projectionTransport_inverse_intertwines
#print axioms projectionTransport_maps_kernel
#print axioms projectionTransport_inverse_maps_kernel
#print axioms operator_inverse_apply_apply
#print axioms operator_apply_inverse_apply
#print axioms projectionTransport_kernelEquiv
#print axioms kernelWindow_center
#print axioms kernelWindow_isOpen
#print axioms kernelTransport_contDiffOn
#print axioms kernelTransport_inverse_contDiffOn
#print axioms kernelAmbientForward_contDiffOn
#print axioms kernelAmbientInverse_contDiffOn
#print axioms kernelChart
#print axioms kernelChart_apply
#print axioms kernelChart_symm_apply

end Cannas.ActualMovingKernel.RawAudit
