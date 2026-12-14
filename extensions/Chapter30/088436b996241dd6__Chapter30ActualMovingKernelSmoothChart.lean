import CannasHarness.Chapter30ActualKernelProjectionTransport
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual open smooth coordinates for a moving projected kernel

The base window is the true open invertibility locus on the input open set. Both
coordinates and their inverse are restrictions of explicitly smooth ambient formulas.
The total space used here has its inherited topology, not an assigned bundle topology.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped Ring ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (P : X → E →L[ℝ] E) (U : Set X) (a : X)

/-- The fixed-origin transport of splittings, in the actual chosen ambient frame. -/
def kernelTransport (x : X) : E →L[ℝ] E :=
  projectionTransport (P x) (P a)

/-- The full region in the given base chart where the chosen transport is a unit. -/
def kernelWindow : Set X :=
  U ∩ {x | IsUnit (kernelTransport P a x)}

/-- The part of the literal zero set of the family of operators over the window. -/
abbrev kernelWindowTotal :=
  {w : X × E // w.1 ∈ kernelWindow P U a ∧ P w.1 w.2 = 0}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem kernelWindow_center (ha : a ∈ U) (h : P a * P a = P a) :
    a ∈ kernelWindow P U a := by
  refine ⟨ha, ?_⟩
  change IsUnit (projectionTransport (P a) (P a))
  rw [projectionTransport_self _ h]
  exact isUnit_one

theorem kernelTransport_contDiffOn {n : ℕ∞ω} (h : ContDiffOn ℝ n P U) :
    ContDiffOn ℝ n (kernelTransport P a) U := by
  unfold kernelTransport projectionTransport
  exact (h.mul contDiffOn_const).add ((contDiffOn_const.sub h).mul contDiffOn_const)

section Complete

variable [CompleteSpace E]

omit [NormedSpace ℝ X] in
theorem kernelWindow_isOpen (hU : IsOpen U) (hP : ContinuousOn (kernelTransport P a) U) :
    IsOpen (kernelWindow P U a) :=
  hP.isOpen_inter_preimage hU Units.isOpen

theorem kernelTransport_inverse_contDiffOn {n : ℕ∞ω} (h : ContDiffOn ℝ n P U) :
    ContDiffOn ℝ n (fun x => (kernelTransport P a x)⁻¹ʳ) (kernelWindow P U a) := by
  intro x hx
  obtain ⟨u, hu⟩ := hx.2
  have hInv : ContDiffAt ℝ n Ring.inverse (kernelTransport P a x) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  have hT := (kernelTransport_contDiffOn P U a h).mono
    (fun y (hy : y ∈ kernelWindow P U a) => hy.1)
  exact hInv.comp_contDiffWithinAt x (hT x hx)

/-- This map of the ambient product restricts to the literal kernel chart. -/
def kernelAmbientForward (w : X × E) : X × E :=
  (w.1, kernelTransport P a w.1 w.2)

/-- The ambient inverse, using the actual operator inverse, never a choice of bases. -/
noncomputable def kernelAmbientInverse (w : X × E) : X × E :=
  (w.1, (kernelTransport P a w.1)⁻¹ʳ w.2)

omit [CompleteSpace E] in
theorem kernelAmbientForward_contDiffOn {n : ℕ∞ω} (h : ContDiffOn ℝ n P U) :
    ContDiffOn ℝ n (kernelAmbientForward P a) (Prod.fst ⁻¹' kernelWindow P U a) := by
  have hT := (kernelTransport_contDiffOn P U a h).comp
    (contDiff_fst.contDiffOn (s := (Prod.fst : X × E → X) ⁻¹' kernelWindow P U a))
    (fun _ (hw : _ ∈ Prod.fst ⁻¹' kernelWindow P U a) => hw.1)
  exact contDiff_fst.contDiffOn.prodMk (hT.clm_apply contDiff_snd.contDiffOn)

theorem kernelAmbientInverse_contDiffOn {n : ℕ∞ω} (h : ContDiffOn ℝ n P U) :
    ContDiffOn ℝ n (kernelAmbientInverse P a) (Prod.fst ⁻¹' kernelWindow P U a) := by
  have hT := (kernelTransport_inverse_contDiffOn P U a h).comp
    (contDiff_fst.contDiffOn (s := (Prod.fst : X × E → X) ⁻¹' kernelWindow P U a))
    (fun _ hw => hw)
  exact contDiff_fst.contDiffOn.prodMk (hT.clm_apply contDiff_snd.contDiffOn)

/-- A genuine base-preserving homeomorphism from the fixed kernel's product onto
the moving kernel. The two component formulas are restrictions of the ambient maps. -/
noncomputable def kernelChart {n : ℕ∞ω} (h : ContDiffOn ℝ n P U)
    (ha : a ∈ U) (idem : ∀ x ∈ U, P x * P x = P x) :
    (kernelWindow P U a × (P a).ker) ≃ₜ kernelWindowTotal P U a := by
  let C := kernelWindow P U a × (P a).ker
  let i : C → X × E := fun w => (w.1.1, w.2.1)
  let F : C → kernelWindowTotal P U a := fun w =>
    ⟨kernelAmbientForward P a (i w), w.1.2,
      projectionTransport_maps_kernel (P w.1) (P a) (idem w.1 w.1.2.1)
        (idem a ha) w.2 w.2.2⟩
  let G : kernelWindowTotal P U a → C := fun w =>
    (⟨w.1.1, w.2.1⟩, ⟨(kernelAmbientInverse P a w.1).2,
      projectionTransport_inverse_maps_kernel (P w.1.1) (P a)
        (idem w.1.1 w.2.1.1) (idem a ha) w.2.1.2 w.1.2 w.2.2⟩)
  refine ⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩
  · intro w
    refine Prod.ext rfl (Subtype.ext ?_)
    exact operator_inverse_apply_apply (kernelTransport P a w.1) w.1.2.2 w.2
  · intro w
    refine Subtype.ext (Prod.ext rfl ?_)
    exact operator_apply_inverse_apply (kernelTransport P a w.1.1) w.2.1.2 w.1.2
  · have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    exact ((kernelAmbientForward_contDiffOn P U a h).continuousOn.comp_continuous
      hi (fun w => w.1.2)).subtype_mk _
  · have hi : Continuous (fun w : kernelWindowTotal P U a => kernelAmbientInverse P a w.1) :=
      (kernelAmbientInverse_contDiffOn P U a h).continuousOn.comp_continuous
        continuous_subtype_val (fun w => w.2.1)
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (hi.snd.subtype_mk _)

theorem kernelChart_apply {n : ℕ∞ω} (h : ContDiffOn ℝ n P U)
    (ha : a ∈ U) (idem : ∀ x ∈ U, P x * P x = P x)
    (w : kernelWindow P U a × (P a).ker) :
    (kernelChart P U a h ha idem w).1 = (w.1.1, kernelTransport P a w.1 w.2) := rfl

theorem kernelChart_symm_apply {n : ℕ∞ω} (h : ContDiffOn ℝ n P U)
    (ha : a ∈ U) (idem : ∀ x ∈ U, P x * P x = P x) (w : kernelWindowTotal P U a) :
    let y := (kernelChart P U a h ha idem).symm w
    (y.1.1, y.2.1) = (w.1.1, (kernelTransport P a w.1.1)⁻¹ʳ w.1.2) := rfl

end Complete

end Cannas.ActualMovingKernel
