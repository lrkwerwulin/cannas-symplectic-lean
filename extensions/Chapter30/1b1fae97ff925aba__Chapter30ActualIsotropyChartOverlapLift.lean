import CannasHarness.Chapter30ActualIsotropyChartEquivariantHomeomorph

/-! A true one-window overlap is the composition of the two actual
native partial charts with the true translating diffeomorphism.
Its open source and target are the exact two restricted overlaps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1780000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L]
local notation "IE" => 𝓘(ℝ,E)
def actualIsotropyChartOverlapLift
    (C₁ C₂ : PartialDiffeomorph IE IE L E ∞) (T : Diffeomorph IE IE L L ∞) :
    PartialDiffeomorph IE IE E E ∞ := by
  exact (C₁.symm.trans T.toPartialDiffeomorph).trans C₂

variable (C₁ C₂ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L E ∞)
  (T : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L L ∞)

theorem actual_isotropy_overlap_lift_source :
    (actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).source=
      C₁.target ∩ (fun v : E=>T (C₁.symm v)) ⁻¹' C₂.source := by
  apply Set.ext
  intro v
  change (v∈C₁.target ∧ C₁.symm v∈(univ:Set L)) ∧ T (C₁.symm v)∈C₂.source ↔
    v∈C₁.target ∧ T (C₁.symm v)∈C₂.source
  simp only [mem_univ,and_true]

theorem actual_isotropy_overlap_lift_target :
    (actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).target=
      C₂.target ∩ (fun v : E=>T.symm (C₂.symm v)) ⁻¹' C₁.source := by
  apply Set.ext
  intro v
  change v∈C₂.target ∧ (C₂.symm v∈(univ:Set L) ∧ T.symm (C₂.symm v)∈C₁.source) ↔
    v∈C₂.target ∧ T.symm (C₂.symm v)∈C₁.source
  simp only [mem_univ,true_and]

theorem actual_isotropy_overlap_lift_apply (v : E) :
    actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T v=C₂ (T (C₁.symm v)) := rfl

theorem actual_isotropy_overlap_lift_symm_apply (v : E) :
    (actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).symm v=C₁ (T.symm (C₂.symm v)) := rfl

theorem actual_isotropy_overlap_lift_symm_source (v : E) :
    v∈(actualIsotropyChartOverlapLift (E:=E) (L:=L) C₂ C₁ T.symm).source ↔
      v∈(actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).target := by
  rw [actual_isotropy_overlap_lift_source,actual_isotropy_overlap_lift_target]

theorem actual_isotropy_overlap_lift_rep (u v : L)
    (hu : u∈C₁.source) (hv : v∈C₂.source) (hvEq : T u=v) :
    C₁ u∈(actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).source ∧
    C₂ v∈(actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).target ∧
    actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T (C₁ u)=C₂ v ∧
    (actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).symm (C₂ v)=C₁ u := by
  let Q := actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T
  have huInv : C₁.symm (C₁ u)=u := C₁.left_inv hu
  have hTu : T (C₁.symm (C₁ u))=v := (congrArg (fun w : L=>T w) huInv).trans hvEq
  have hS : C₁ u ∈ Q.source := by
    rw [actual_isotropy_overlap_lift_source]
    refine ⟨C₁.map_source hu,?_⟩
    change T (C₁.symm (C₁ u))∈C₂.source
    exact hTu.symm ▸ hv
  have hF : Q (C₁ u)=C₂ v :=
    (actual_isotropy_overlap_lift_apply C₁ C₂ T (C₁ u)).trans (congrArg (fun w : L=>C₂ w) hTu)
  exact ⟨hS,hF ▸ Q.map_source hS,hF,hF ▸ Q.left_inv hS⟩

#print axioms actual_isotropy_overlap_lift_source
#print axioms actual_isotropy_overlap_lift_target
#print axioms actual_isotropy_overlap_lift_apply
#print axioms actual_isotropy_overlap_lift_symm_apply
#print axioms actual_isotropy_overlap_lift_rep
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap
