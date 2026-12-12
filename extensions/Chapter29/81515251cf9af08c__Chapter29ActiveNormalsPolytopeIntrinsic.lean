import CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
namespace CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)

/-- Two-sided feasible infinitesimal straight directions. This depends
ONLY on the actual set and base point, not on a halfspace presentation. -/
def actualTwoSidedAffineDirections (x : D→L[ℝ]ℝ) : Set (D→L[ℝ]ℝ) :=
  {u | ∃r : ℝ,0<r ∧ ∀t : ℝ,|t|<r → x+t•u∈P}

private theorem mem_actual_selected_carrier (x : D→L[ℝ]ℝ) :
    x∈P ↔∀i : S.indices,x (normal i.val).val≤bounds i.val := by
  have h := congrArg (fun T : Set (D→L[ℝ]ℝ)↦x∈T) S.carrier
  change (x∈P)=(∀i∈S.indices,x (normal i).val≤bounds i) at h
  rw [h]
  exact ⟨fun hy i↦hy i.val i.property,fun hy i hi↦hy ⟨i,hi⟩⟩

/-- Characterize the local two-sided feasible directions using ALL
actual active inequalities. Strict inactive inequalities need no
differential constraint; finitely many allow one true common radius. -/
theorem actualTwoSidedAffineDirections_iff_active (x : D→L[ℝ]ℝ) (hx : x∈P) (u : D→L[ℝ]ℝ) :
    u∈actualTwoSidedAffineDirections P x↔∀i : S.indices,
      x (normal i.val).val=bounds i.val→u (normal i.val).val=0 := by
  classical
  constructor
  · rintro ⟨r,hr,hR⟩ i hi
    have hp : 0<r/2 := by linarith
    have hn : -(r/2)<0 := by linarith
    have htp : |r/2|<r := by rw [abs_of_pos hp];linarith
    have htn : |-(r/2)|<r := by rw [abs_of_neg hn,neg_neg];linarith
    have ha := (mem_actual_selected_carrier Gamma normal bounds P S _).mp (hR (r/2) htp) i
    have hb := (mem_actual_selected_carrier Gamma normal bounds P S _).mp (hR (-(r/2)) htn) i
    simp only [add_apply,smul_apply,smul_eq_mul,hi] at ha hb
    by_contra hu
    rcases lt_or_gt_of_ne hu with h|h
    · linarith [mul_pos_of_neg_of_neg hn h]
    · linarith [mul_pos hp h]
  · intro hu
    let J := {i : S.indices // x (normal i.val).val≠bounds i.val}
    let O : Set ℝ := ⋂i : J,{t : ℝ | (x+t•u) (normal i.val.val).val<bounds i.val.val}
    have hop : IsOpen O := by
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ (normal i.val.val).val).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
    have hz : (0:ℝ)∈O := by
      apply Set.mem_iInter.mpr
      intro i
      have hle := (mem_actual_selected_carrier Gamma normal bounds P S x).mp hx i.val
      change (x+(0:ℝ)•u) (normal i.val.val).val<bounds i.val.val
      simpa only [zero_smul,add_zero] using lt_of_le_of_ne hle i.property
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hz)
    refine ⟨r,hr,?_⟩
    intro t ht
    have ht0 : t∈O := hR (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht)
    apply (mem_actual_selected_carrier Gamma normal bounds P S _).mpr
    intro i
    by_cases hi : x (normal i.val).val=bounds i.val
    · simp [hi,hu i hi]
    · exact ((Set.mem_iInter.mp ht0) (⟨i,hi⟩ : J)).le

theorem actualTwoSidedAffineDirections_iff_active_annihilator (x : D→L[ℝ]ℝ) (hx : x∈P) (u : D→L[ℝ]ℝ) :
    u∈actualTwoSidedAffineDirections P x↔
      u.toLinearMap∈(actualActiveOriginalNormalSpan Gamma normal bounds P S x).dualAnnihilator := by
  rw [actualTwoSidedAffineDirections_iff_active Gamma normal bounds P S x hx,Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    have hs : actualActiveOriginalNormalSpan Gamma normal bounds P S x ≤ LinearMap.ker u.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro v ⟨i,hi,rfl⟩
      exact h i hi
    exact fun _ hv↦hs hv
  · intro h i hi
    exact h _ (Submodule.subset_span ⟨i,hi,rfl⟩)

/-- The full active span is truly independent of the valid finite
halfspace presentation of the same polytope. The proof first identifies
both annihilators with one intrinsic two-sided local direction set. -/
theorem actualActiveOriginalNormalSpan_presentation_independent [FiniteDimensional ℝ D]
    {I' : Type*} (Gamma' : AddSubgroup D) (normal' : I'→Gamma') (bounds' : I'→ℝ)
    (S' : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma' normal') bounds' P)
    (x : D→L[ℝ]ℝ) (hx : x∈P) :
    actualActiveOriginalNormalSpan Gamma normal bounds P S x=
      actualActiveOriginalNormalSpan Gamma' normal' bounds' P S' x := by
  apply Subspace.dualAnnihilator_inj.mp
  ext u
  let uC : D→L[ℝ]ℝ := u.toContinuousLinearMap
  exact ((actualTwoSidedAffineDirections_iff_active_annihilator Gamma normal bounds P S x hx uC).symm).trans
    (actualTwoSidedAffineDirections_iff_active_annihilator Gamma' normal' bounds' P S' x hx uC)
end CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic
