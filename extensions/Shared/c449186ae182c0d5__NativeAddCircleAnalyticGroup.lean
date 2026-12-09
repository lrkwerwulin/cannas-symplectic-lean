import CannasHarness.NativeAddCircleManifold

noncomputable section
open Set
open scoped Manifold ContDiff

namespace CannasHarness.NativeDelzant

theorem pullChartedSpace_contMDiff {H F X Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y]
    (I : ModelWithCorners ℝ F H) (n : ℕ∞ω) [IsManifold I n Y] (e : X ≃ₜ Y) :
    letI : ChartedSpace H X := pullChartedSpace e
    ContMDiff I I n (e : X → Y) := by
  letI : ChartedSpace H X := pullChartedSpace e
  change ContMDiff I I n (e : X → Y)
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  have h : ContMDiffAt I I n (id : Y → Y) (e x) := contMDiffAt_id
  have heq : (extChartAt I (e x) ∘ (e : X → Y) ∘ (extChartAt I x).symm) =
      (extChartAt I (e x) ∘ id ∘ (extChartAt I (e x)).symm) := by
    rw [extChartAt_coe_symm, extChartAt_coe_symm]
    funext y
    change extChartAt I (e x) (e (e.symm ((chartAt H (e x)).symm (I.symm y)))) =
      extChartAt I (e x) ((chartAt H (e x)).symm (I.symm y))
    rw [e.apply_symm_apply]
  rw [heq]
  exact (contMDiffAt_iff.mp h).2

theorem pullChartedSpace_symm_contMDiff {H F X Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y]
    (I : ModelWithCorners ℝ F H) (n : ℕ∞ω) [IsManifold I n Y] (e : X ≃ₜ Y) :
    letI : ChartedSpace H X := pullChartedSpace e
    ContMDiff I I n (e.symm : Y → X) := by
  letI : ChartedSpace H X := pullChartedSpace e
  change ContMDiff I I n (e.symm : Y → X)
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have h : ContMDiffAt I I n (id : Y → Y) y := contMDiffAt_id
  have heq : (extChartAt I (e.symm y) ∘ (e.symm : Y → X) ∘ (extChartAt I y).symm) =
      (extChartAt I y ∘ id ∘ (extChartAt I y).symm) := by
    funext t
    simp only [Function.comp_apply, id_eq, extChartAt_coe]
    change I (chartAt H (e (e.symm y)) (e (e.symm ((extChartAt I y).symm t)))) =
      I (chartAt H y ((extChartAt I y).symm t))
    simp only [e.apply_symm_apply]
  rw [heq]
  exact (contMDiffAt_iff.mp h).2

local notation "U" => AddCircle (1 : ℝ)
local notation "I₁" => (𝓡 1)

attribute [local instance] unitAddCircleChartedSpace

theorem unitAddCirclePhase_analytic :
    ContMDiff I₁ I₁ ω (unitAddCirclePhase : U → Circle) :=
  pullChartedSpace_contMDiff I₁ ω unitAddCirclePhase

theorem unitAddCirclePhase_symm_analytic :
    ContMDiff I₁ I₁ ω (unitAddCirclePhase.symm : Circle → U) :=
  pullChartedSpace_symm_contMDiff I₁ ω unitAddCirclePhase

theorem unitAddCircle_add_analytic :
    ContMDiff (ModelWithCorners.prod I₁ I₁) I₁ ω (fun p : U × U => p.1 + p.2) := by
  have hm : ContMDiff (ModelWithCorners.prod I₁ I₁) I₁ ω (fun p : Circle × Circle => p.1 * p.2) :=
    ContMDiffMul.contMDiff_mul
  have h := unitAddCirclePhase_symm_analytic.comp
    (hm.comp (unitAddCirclePhase_analytic.prodMap unitAddCirclePhase_analytic))
  convert h using 1
  funext p
  change p.1 + p.2 = unitAddCirclePhase.symm (unitAddCirclePhase p.1 * unitAddCirclePhase p.2)
  apply unitAddCirclePhase.injective
  rw [unitAddCirclePhase.apply_symm_apply]
  simpa only [unitAddCirclePhase, AddCircle.homeomorphCircle_apply] using
    (AddCircle.toCircle_add p.1 p.2)

theorem unitAddCircle_neg_analytic : ContMDiff I₁ I₁ ω (fun x : U => -x) := by
  have hi : ContMDiff I₁ I₁ ω (fun z : Circle => z⁻¹) := LieGroup.contMDiff_inv
  have h := unitAddCirclePhase_symm_analytic.comp (hi.comp unitAddCirclePhase_analytic)
  convert h using 1
  funext p
  change -p = unitAddCirclePhase.symm (unitAddCirclePhase p)⁻¹
  apply unitAddCirclePhase.injective
  rw [unitAddCirclePhase.apply_symm_apply]
  simpa only [unitAddCirclePhase, AddCircle.homeomorphCircle_apply] using (AddCircle.toCircle_neg p)

theorem unitAddCircle_analyticLieAddGroup : LieAddGroup I₁ ω U :=
  { unitAddCircle_analytic with
  contMDiff_add := unitAddCircle_add_analytic
  contMDiff_neg := unitAddCircle_neg_analytic }

end CannasHarness.NativeDelzant
