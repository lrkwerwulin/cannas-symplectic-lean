import CannasHarness.Chapter30ActualVectorMomentBandJets
import CannasHarness.Chapter30ActualVectorBandPulledSymplectic

/-! True product of the original level's native chart and the
literal open moment ball. The inverse chart differential is an
actual base derivative times the identity, not a product witness
assumed independently of the original charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {F Y Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z] [ChartedSpace F Z]
  (A : Opens Y)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IZ" => ModelWithCorners.prod IF IY
local notation "IH" => 𝓘(ℝ,F×Y)

def actualBookNativeSplitMomentChart (z₀ : Z) (t₀ : A) :
    OpenPartialHomeomorph (F×Y) (Z×A) :=
  (chartAt F z₀).symm.prod (A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩).symm

omit [NormedSpace ℝ F] [NormedSpace ℝ Y] in
theorem actual_book_native_split_chart_source (z₀ : Z) (t₀ : A) :
    (actualBookNativeSplitMomentChart A z₀ t₀).source=(chartAt F z₀).target ×ˢ (A:Set Y) := by
  change (chartAt F z₀).target ×ˢ (A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩).target=_
  rw [Opens.openPartialHomeomorphSubtypeCoe_target]

omit [NormedSpace ℝ Y] in
private theorem actual_book_native_open_value_inverse (t₀ : A) {t : Y} (ht : t∈A) :
    ((A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩).symm t : Y)=t := by
  let e := A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩
  have he : t∈e.target := by rwa [Opens.openPartialHomeomorphSubtypeCoe_target]
  exact e.right_inv he

private theorem actual_book_native_open_inverse_smoothAt (t₀ : A) {t : Y} (ht : t∈A) :
    ContMDiffAt IY IY ∞ (A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩).symm t := by
  let e := A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩
  apply (ContMDiffAt.subtypeVal_comp_iff A e.symm t).mp
  have h : id =ᶠ[𝓝 t] (Subtype.val : A→Y) ∘ e.symm :=
    Filter.eventuallyEq_of_mem (A.isOpen.mem_nhds ht) (fun _ hq => (actual_book_native_open_value_inverse A t₀ hq).symm)
  exact (contMDiffAt_id (I:=IY) (n:=∞)).congr_of_eventuallyEq h.symm

private theorem actual_book_native_open_inverse_mfderiv (t₀ : A) {t : Y} (ht : t∈A) :
    (show Y→L[ℝ]Y from mfderiv IY IY (A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩).symm t)=
      ContinuousLinearMap.id ℝ Y := by
  let e := A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩
  let T : Y→L[ℝ]Y := mfderiv IY IY e.symm t
  have hEq : (Subtype.val : A→Y) ∘ e.symm =ᶠ[𝓝 t] id :=
    Filter.eventuallyEq_of_mem (A.isOpen.mem_nhds ht) (fun _ hq => actual_book_native_open_value_inverse A t₀ hq)
  let B : Y→L[ℝ]Y := mfderiv IY IY (Subtype.val : A→Y) (e.symm t)
  have hC : (show Y→L[ℝ]Y from mfderiv IY IY ((Subtype.val : A→Y) ∘ e.symm) t)=B.comp T :=
    mfderiv_comp t ((contMDiff_subtype_val (I:=IY) (U:=A) (n:=∞)).mdifferentiableAt (by simp))
      ((actual_book_native_open_inverse_smoothAt A t₀ ht).mdifferentiableAt (by simp))
  have hB : B=ContinuousLinearMap.id ℝ Y := actual_vector_open_subtype_val_mfderiv A (e.symm t)
  have hT : (show Y→L[ℝ]Y from mfderiv IY IY ((Subtype.val : A→Y) ∘ e.symm) t)=T :=
    hC.trans (by rw [hB,ContinuousLinearMap.id_comp])
  exact hT.symm.trans ((hEq.mfderiv_eq (I:=IY) (I':=IY)).trans mfderiv_id)

omit [NormedSpace ℝ F] [NormedSpace ℝ Y] in
theorem actual_book_native_split_moment_chart_value (z₀ : Z) (t₀ : A) (q : F×Y)
    (hq : q∈(actualBookNativeSplitMomentChart A z₀ t₀).source) :
    (actualBookNativeSplitMomentChart A z₀ t₀ q).1=(chartAt F z₀).symm q.1 ∧
      ((actualBookNativeSplitMomentChart A z₀ t₀ q).2:Y)=q.2 := by
  rw [actual_book_native_split_chart_source] at hq
  exact ⟨rfl,actual_book_native_open_value_inverse A t₀ hq.2⟩

variable [IsManifold 𝓘(ℝ,F) ∞ Z]

theorem actual_book_native_split_moment_chart_smooth (z₀ : Z) (t₀ : A) :
    ContMDiffOn IH IH ∞ (actualBookNativeSplitMomentChart (F:=F) A z₀ t₀)
      (actualBookNativeSplitMomentChart (F:=F) A z₀ t₀).source := by
  let e := A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩
  have h₁ : ContMDiffOn IF IF ∞ (chartAt F z₀).symm (chartAt F z₀).target :=
    contMDiffOn_chart_symm (I:=IF) (x:=z₀)
  have h₂ : ContMDiffOn IY IY ∞ e.symm (A:Set Y) :=
    fun _ ht => (actual_book_native_open_inverse_smoothAt A t₀ ht).contMDiffWithinAt
  rw [actual_book_native_split_chart_source]
  change ContMDiffOn IH IH ∞ (Prod.map (chartAt F z₀).symm e.symm)
    ((chartAt F z₀).target ×ˢ (A:Set Y))
  rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
  exact h₁.prodMap h₂

theorem actual_book_native_split_moment_chart_jet (z₀ : Z) (t₀ : A) (q : F×Y)
    (hq : q∈(actualBookNativeSplitMomentChart A z₀ t₀).source) :
    (show (F×Y)→L[ℝ](F×Y) from mfderiv IH IH (actualBookNativeSplitMomentChart A z₀ t₀) q)=
      (show F→L[ℝ]F from mfderiv IF IF (chartAt F z₀).symm q.1).prodMap
        (ContinuousLinearMap.id ℝ Y) := by
  let e := A.openPartialHomeomorphSubtypeCoe ⟨t₀⟩
  rw [actual_book_native_split_chart_source] at hq
  have h₁ : MDifferentiableAt IF IF (chartAt F z₀).symm q.1 :=
    ((contMDiffOn_chart_symm (I:=IF) (n:=∞) (x:=z₀)).contMDiffAt
      ((chartAt F z₀).open_target.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt IY IY e.symm q.2 :=
    (actual_book_native_open_inverse_smoothAt A t₀ hq.2).mdifferentiableAt (by simp)
  change (show (F×Y)→L[ℝ](F×Y) from mfderiv IH IH (Prod.map (chartAt F z₀).symm e.symm) q)=_
  rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod,mfderiv_prodMap h₁ h₂,
    show mfderiv IY IY e.symm q.2=ContinuousLinearMap.id ℝ Y from
      actual_book_native_open_inverse_mfderiv A t₀ hq.2]

#print axioms actual_book_native_split_moment_chart_value
#print axioms actual_book_native_split_moment_chart_smooth
#print axioms actual_book_native_split_moment_chart_jet
end CannasHarness.Smooth.Ch30BookCircle
