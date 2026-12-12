import CannasHarness.Chapter29OriginalKernelTorusCoordinates
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
namespace CannasHarness.KernelTorusRaw.Generic
variable {J K C : Type*} [Fintype J] [Fintype K] [Fintype C] [DecidableEq K]
  (A : J→K→ℤ) (e : K⊕C≃J) (hP : ∀k l,A (e (Sum.inl k)) l=if k=l then 1 else 0)
example : Nonempty ((literalIntegerTorusMap A).ker≃ₜ*(C→Circle)) := ⟨pivotKernelTorusHomeomorph A e hP⟩
example (z : (literalIntegerTorusMap A).ker) :
    (pivotKernelTorusHomeomorph A e hP).symm (pivotKernelTorusHomeomorph A e hP z)=z :=
  (pivotKernelTorusHomeomorph A e hP).symm_apply_apply z
example (u : C→Circle) :
    pivotKernelTorusHomeomorph A e hP ((pivotKernelTorusHomeomorph A e hP).symm u)=u :=
  (pivotKernelTorusHomeomorph A e hP).apply_symm_apply u
example : Continuous (pivotKernelTorusHomeomorph A e hP) := (pivotKernelTorusHomeomorph A e hP).continuous
example : Continuous (pivotKernelTorusHomeomorph A e hP).symm := (pivotKernelTorusHomeomorph A e hP).symm.continuous
example (z w : (literalIntegerTorusMap A).ker) :
    pivotKernelTorusHomeomorph A e hP (z*w)=pivotKernelTorusHomeomorph A e hP z*pivotKernelTorusHomeomorph A e hP w :=
  (pivotKernelTorusHomeomorph A e hP).map_mul z w
example (u : C→Circle) : literalIntegerTorusMap A (pivotTorusFill A e u)=1 := pivotTorusFill_kernel A e hP u
end CannasHarness.KernelTorusRaw.Generic
namespace CannasHarness.KernelTorusRaw.Original
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "C" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "F" => actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "G" => actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
example : Nonempty (ActualOriginalNormalPivotData (n := n) Gamma normal S.indices) :=
  exists_actual_original_normal_pivots Gamma normal bounds P S hCompact q hq hPrim hCharts
example (k : Fin n) : normal ((G).index k).val=(G).basis k := (G).normal_value k
example : Function.Injective (G).index := (G).index.injective
example : Nonempty ((literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker≃ₜ*(C→Circle)) := ⟨F⟩
example (z : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) (c : C) :
    F z c=z.val c.val := actualOriginalKernelTorusHomeomorph_forward Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts z c
example (u : C→Circle) :
    let G0 := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
    letI : Fintype {i : S.indices // i∉Set.range G0.index} := Fintype.ofFinite _
    ((F).symm u).val=pivotTorusFill (actualSelectedNormalCoordinates Gamma normal G0.basis S.indices)
      (actualPivotIndexEquiv G0.index) u :=
  actualOriginalKernelTorusHomeomorph_inverse_value Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts u
example (z : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker) : (F).symm (F z)=z := (F).symm_apply_apply z
example (u : C→Circle) : F ((F).symm u)=u := (F).apply_symm_apply u
example : Continuous F := (F).continuous
example : Continuous (F).symm := (F).symm.continuous
example (z : {z : S.indices→ℂ // actualRestrictedKernelMoment Gamma normal bounds S.indices z=0}) :
    actualOriginalLevelMomentBase Gamma normal bounds P S z∈P := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z
example (z : {z : S.indices→ℂ // actualRestrictedKernelMoment Gamma normal bounds S.indices z=0}) :
    Nonempty ((literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker≃ₜ*
      (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact
        (actualOriginalLevelMomentBase Gamma normal bounds P S z)
        (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z) hPrim hCharts→Circle)) :=
  ⟨actualOriginalKernelTorusFromLevel Gamma normal Z0 bounds P S hCompact hPrim hCharts z⟩
end CannasHarness.KernelTorusRaw.Original
namespace CannasHarness.KernelTorusRaw.SignedExample
/-- Nontrivial negative original column: map(a,b)=a*b^(-2). -/
def signedA : (Fin 1⊕Fin 1)→Fin 1→ℤ := Sum.elim (fun _ _↦1) (fun _ _↦-2)
def signedE : Fin 1⊕Fin 1≃Fin 1⊕Fin 1 := Equiv.refl _
theorem signedPivot : ∀k l,signedA (signedE (Sum.inl k)) l=if k=l then 1 else 0 := by
  intro k l
  simp [signedA,signedE,Subsingleton.elim k l]
example (u : Fin 1→Circle) :
    ((pivotKernelTorusHomeomorph signedA signedE signedPivot).symm u).val (Sum.inr 0)=u 0 :=
  pivotTorusFill_free signedA signedE u 0
example (u : Fin 1→Circle) :
    ((pivotKernelTorusHomeomorph signedA signedE signedPivot).symm u).val (Sum.inl 0)=(u 0)^2 := by
  change pivotTorusFill signedA signedE u (signedE (Sum.inl 0))=(u 0)^2
  rw [pivotTorusFill_pivot]
  simp [signedA,signedE]
  change (u 0)^(2 : ℤ)=(u 0)^(2 : ℕ)
  exact zpow_natCast (u 0) 2
example (u : Fin 1→Circle) :
    literalIntegerTorusMap signedA ((pivotKernelTorusHomeomorph signedA signedE signedPivot).symm u).val=1 :=
  ((pivotKernelTorusHomeomorph signedA signedE signedPivot).symm u).property
end CannasHarness.KernelTorusRaw.SignedExample

#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotTorusFill
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotTorusFill_pivot
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotTorusFill_free
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotTorusFill_continuous
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotTorusMap_factor
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotTorusFill_kernel
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotKernelTorusHomeomorph
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotKernelTorusHomeomorph_forward
#print axioms CannasHarness.Chapter28PivotKernelTorusHomeomorph.pivotKernelTorusHomeomorph_inverse_value
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.actualPivotIndexEquiv
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.actualPivotIndexEquiv_pivot
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.actualPivotIndexEquiv_free
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.actual_kernel_basis_independent_any_index
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.actualKernelBasisHomeomorph
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.actualKernelBasisHomeomorph_value
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.exists_actual_original_normal_pivots
#print axioms CannasHarness.Chapter29OriginalKernelPivotData.actualOriginalNormalPivotData
#print axioms CannasHarness.Chapter29OriginalKernelTorusCoordinates.ActualOriginalKernelFreePhaseIndex
#print axioms CannasHarness.Chapter29OriginalKernelTorusCoordinates.actualOriginalKernelTorusHomeomorph
#print axioms CannasHarness.Chapter29OriginalKernelTorusCoordinates.actualOriginalKernelTorusHomeomorph_forward
#print axioms CannasHarness.Chapter29OriginalKernelTorusCoordinates.actualOriginalKernelTorusHomeomorph_inverse_value
#print axioms CannasHarness.Chapter29OriginalKernelTorusCoordinates.actualOriginalLevelMomentBase
#print axioms CannasHarness.Chapter29OriginalKernelTorusCoordinates.actualOriginalLevelMomentBase_mem
#print axioms CannasHarness.Chapter29OriginalKernelTorusCoordinates.actualOriginalKernelTorusFromLevel
#print axioms CannasHarness.KernelTorusRaw.SignedExample.signedA
#print axioms CannasHarness.KernelTorusRaw.SignedExample.signedE
#print axioms CannasHarness.KernelTorusRaw.SignedExample.signedPivot
