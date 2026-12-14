import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
namespace CannasHarness.Chapter28ActualCompactFullHaarProjection

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Haar probability normalized on the entire compact group.
This does not select a connected component or a phase cover. -/
def actualCompactWholeHaar : Measure H :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts H)

instance actualCompactWholeHaar_probability : IsProbabilityMeasure (actualCompactWholeHaar (H:=H)) :=
  isProbabilityMeasure_iff.mpr (haarMeasure_self
    (K₀:=(⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts H)))

instance actualCompactWholeHaar_leftInvariant :
    IsMulLeftInvariant (actualCompactWholeHaar (H:=H)) := by
  unfold actualCompactWholeHaar
  infer_instance

private theorem actualCompactFixedProjection_integrable
    (ρ : H →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (U : Submodule ℝ E) (P : E →L[ℝ] U) (x : E) :
    Integrable (fun g : H ↦ P (ρ g⁻¹ x)) actualCompactWholeHaar := by
  have hγ : Continuous (fun g : H ↦ ρ g⁻¹) := hρ.comp continuous_inv
  have h : Continuous (fun g : H ↦ P (ρ g⁻¹ x)) :=
    P.continuous.comp (hγ.clm_apply continuous_const)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A real projection into the actual passive subspace, averaged
against the Haar probability on the full compact group. -/
def actualCompactFullHaarProjection
    (ρ : H →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (U : Submodule ℝ E) (P : E →L[ℝ] U) : E →ₗ[ℝ] U where
  toFun x := ∫ g : H, P (ρ g⁻¹ x) ∂actualCompactWholeHaar
  map_add' x y := by
    simp_rw [map_add]
    exact integral_add (actualCompactFixedProjection_integrable ρ hρ U P x)
      (actualCompactFixedProjection_integrable ρ hρ U P y)
  map_smul' t x := by
    simp_rw [RingHom.id_apply,map_smul]
    exact integral_smul t (fun g : H ↦ P (ρ g⁻¹ x))

theorem actualCompactFullHaarProjection_apply
    (ρ : H →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (U : Submodule ℝ E) (P : E →L[ℝ] U) (x : E) :
    actualCompactFullHaarProjection ρ hρ U P x =
      ∫ g : H, P (ρ g⁻¹ x) ∂actualCompactWholeHaar := rfl

/-- Left translation of the full normalized Haar probability makes
the map equivariant for the trivial action on the pointwise fixed range. -/
theorem actualCompactFullHaarProjection_invariant
    (ρ : H →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (U : Submodule ℝ E) (P : E →L[ℝ] U) (h : H) (x : E) :
    actualCompactFullHaarProjection ρ hρ U P (ρ h x) =
      actualCompactFullHaarProjection ρ hρ U P x := by
  rw [actualCompactFullHaarProjection_apply,actualCompactFullHaarProjection_apply]
  rw [← integral_mul_left_eq_self (μ := actualCompactWholeHaar)
    (fun g : H ↦ P (ρ g⁻¹ (ρ h x))) h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  have he : ρ ((h*g)⁻¹)*ρ h = ρ g⁻¹ := by
    rw [← map_mul]
    simp [mul_inv_rev,mul_assoc]
  exact congrArg (fun A : E →L[ℝ] E ↦ P (A x)) he

theorem actualCompactFullHaarProjection_retracts
    (ρ : H →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (U : Submodule ℝ E) [CompleteSpace U] (P : E →L[ℝ] U)
    (hP : ∀ u : U, P u.val = u) (hFix : ∀ (h : H) (u : U), ρ h u.val = u.val)
    (u : U) :
    actualCompactFullHaarProjection ρ hρ U P u.val = u := by
  rw [actualCompactFullHaarProjection_apply]
  simp_rw [hFix,hP,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

/-- With no invariant complement as input, the kernel of the
actual average is an invariant direct complement. -/
theorem exists_actualCompactFullHaarInvariantComplement [FiniteDimensional ℝ E]
    (ρ : H →* (E →L[ℝ] E)) (hρ : Continuous ρ)
    (U : Submodule ℝ E) (hFix : ∀ (h : H) (u : U), ρ h u.val = u.val) :
    ∃ P : E →L[ℝ] U,
      (∀ u : U, P u.val = u) ∧
      let A := actualCompactFullHaarProjection ρ hρ U P
      (∀ u : U, A u.val = u) ∧ (∀ (h : H) (x : E), A (ρ h x) = A x) ∧
        IsCompl U A.ker ∧ ∀ (h : H) (x : A.ker), ρ h x.val ∈ A.ker := by
  obtain ⟨V,hV⟩ := U.exists_isCompl
  let P : E →L[ℝ] U := (U.projectionOnto V hV).toContinuousLinearMap
  have hP (u : U) : P u.val = u := Submodule.projectionOnto_apply_left hV u
  let A := actualCompactFullHaarProjection ρ hρ U P
  have hR := actualCompactFullHaarProjection_retracts ρ hρ U P hP hFix
  have hI := actualCompactFullHaarProjection_invariant ρ hρ U P
  refine ⟨P,hP,hR,hI,LinearMap.isCompl_of_proj hR,?_⟩
  intro h x
  change A (ρ h x.val) = 0
  rw [hI]
  exact x.property

#print axioms actualCompactFullHaarProjection_apply
#print axioms actualCompactFullHaarProjection_invariant
#print axioms actualCompactFullHaarProjection_retracts
#print axioms exists_actualCompactFullHaarInvariantComplement
end CannasHarness.Chapter28ActualCompactFullHaarProjection
