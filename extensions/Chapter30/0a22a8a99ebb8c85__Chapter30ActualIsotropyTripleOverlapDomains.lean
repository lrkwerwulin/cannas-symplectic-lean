import CannasHarness.Chapter30ActualIsotropyChartOverlapLift

/-! Three actual charts: compute the strict triple domains of the
two successive lifts, then compare with the direct lift of the
composed translator, restricting the comparison exactly there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
open Ch30ActualSameWindowIsotropyOverlap

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L]
local notation "IE" => 𝓘(ℝ,E)

def actualIsotropyTripleOverlapLift
    (C₁ C₂ C₃ : PartialDiffeomorph IE IE L E ∞) (T S : Diffeomorph IE IE L L ∞) :
    PartialDiffeomorph IE IE E E ∞ :=
  (actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T).trans
    (actualIsotropyChartOverlapLift (E:=E) (L:=L) C₂ C₃ S)

variable (C₁ C₂ C₃ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L E ∞)
  (T S : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L L ∞)

theorem actual_isotropy_triple_overlap_source :
    (actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).source=
      C₁.target ∩ (fun z : E=>T (C₁.symm z)) ⁻¹' C₂.source ∩
        (fun z : E=>S (T (C₁.symm z))) ⁻¹' C₃.source := by
  let F := actualIsotropyChartOverlapLift C₁ C₂ T
  let G := actualIsotropyChartOverlapLift C₂ C₃ S
  apply Set.ext
  intro z
  change (z∈F.source ∧ F z∈G.source) ↔
    (z∈C₁.target ∧ T (C₁.symm z)∈C₂.source) ∧ S (T (C₁.symm z))∈C₃.source
  have hF (p : E) : p∈F.source ↔ p∈C₁.target ∧ T (C₁.symm p)∈C₂.source := by
    rw [actual_isotropy_overlap_lift_source]
    rfl
  have hG (p : E) : p∈G.source ↔ p∈C₂.target ∧ S (C₂.symm p)∈C₃.source := by
    rw [actual_isotropy_overlap_lift_source]
    rfl
  constructor
  · rintro ⟨hz,hgz⟩
    have h₁ := (hF z).mp hz
    have h₂ := (hG (F z)).mp hgz
    have he : C₂.symm (F z)=T (C₁.symm z) := C₂.left_inv h₁.2
    exact ⟨h₁,(congrArg (fun x : L=>S x) he) ▸ h₂.2⟩
  · rintro ⟨h₁,h₂⟩
    have he : C₂.symm (F z)=T (C₁.symm z) := C₂.left_inv h₁.2
    exact ⟨(hF z).mpr h₁,(hG (F z)).mpr
      ⟨C₂.map_source h₁.2,(congrArg (fun x : L=>S x) he).symm ▸ h₂⟩⟩

theorem actual_isotropy_triple_reversed_source_iff (z : E) :
    z∈(actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₃ C₂ C₁ S.symm T.symm).source ↔
      z∈(actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).target := by
  change (z∈(actualIsotropyChartOverlapLift C₃ C₂ S.symm).source ∧
    (actualIsotropyChartOverlapLift C₃ C₂ S.symm) z∈(actualIsotropyChartOverlapLift C₂ C₁ T.symm).source) ↔
    (z∈(actualIsotropyChartOverlapLift C₂ C₃ S).target ∧
      (actualIsotropyChartOverlapLift C₂ C₃ S).symm z∈(actualIsotropyChartOverlapLift C₁ C₂ T).target)
  exact and_congr (actual_isotropy_overlap_lift_symm_source C₂ C₃ S z)
    (actual_isotropy_overlap_lift_symm_source C₁ C₂ T ((actualIsotropyChartOverlapLift C₂ C₃ S).symm z))

theorem actual_isotropy_triple_overlap_target :
    (actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).target=
      C₃.target ∩ (fun z : E=>S.symm (C₃.symm z)) ⁻¹' C₂.source ∩
        (fun z : E=>T.symm (S.symm (C₃.symm z))) ⁻¹' C₁.source := by
  apply Set.ext
  intro z
  refine (actual_isotropy_triple_reversed_source_iff C₁ C₂ C₃ T S z).symm.trans ?_
  rw [actual_isotropy_triple_overlap_source]

theorem actual_isotropy_triple_source_subset_direct :
    (actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).source ⊆
      (actualIsotropyChartOverlapLift C₁ C₃ (T.trans S)).source := by
  intro z hz
  rw [actual_isotropy_triple_overlap_source] at hz
  rw [actual_isotropy_overlap_lift_source]
  exact ⟨hz.1.1,hz.2⟩

theorem actual_isotropy_triple_target_subset_direct :
    (actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).target ⊆
      (actualIsotropyChartOverlapLift C₁ C₃ (T.trans S)).target := by
  intro z hz
  rw [actual_isotropy_triple_overlap_target] at hz
  rw [actual_isotropy_overlap_lift_target]
  exact ⟨hz.1.1,hz.2⟩

theorem actual_isotropy_triple_overlap_forward_cocycle :
    EqOn (actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S : E→E)
      (actualIsotropyChartOverlapLift C₁ C₃ (T.trans S) : E→E)
      (actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).source := by
  intro z hz
  rw [actual_isotropy_triple_overlap_source] at hz
  have he : C₂.symm (C₂ (T (C₁.symm z)))=T (C₁.symm z) := C₂.left_inv hz.1.2
  exact congrArg (fun u : L=>C₃ (S u)) he

theorem actual_isotropy_triple_overlap_inverse_cocycle :
    EqOn ((actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).symm : E→E)
      ((actualIsotropyChartOverlapLift C₁ C₃ (T.trans S)).symm : E→E)
      (actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S).target := by
  intro z hz
  rw [actual_isotropy_triple_overlap_target] at hz
  have he : C₂.symm (C₂ (S.symm (C₃.symm z)))=S.symm (C₃.symm z) :=
    C₂.left_inv hz.1.2
  exact congrArg (fun u : L=>C₁ (T.symm u)) he

#print axioms actual_isotropy_triple_overlap_source
#print axioms actual_isotropy_triple_overlap_target
#print axioms actual_isotropy_triple_source_subset_direct
#print axioms actual_isotropy_triple_target_subset_direct
#print axioms actual_isotropy_triple_overlap_forward_cocycle
#print axioms actual_isotropy_triple_overlap_inverse_cocycle
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
