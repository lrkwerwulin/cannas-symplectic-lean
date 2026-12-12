import CannasHarness.Chapter29OriginalKernelTorusCoordinates
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28ActiveFaceVertex
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))

/-- Stronger ACTUAL pivot data for a chosen moment value:EVERY active
support is among the pivot indices. The existing global pivot choice
did not retain this coverage for an arbitrary current value. -/
structure ActualBoundaryPivotData (xi : D→L[ℝ]ℝ) where
  pivot : ActualOriginalNormalPivotData (n:=n) Gamma normal S.indices
  vertex : D→L[ℝ]ℝ
  vertex_extreme : vertex∈P.extremePoints ℝ
  pivot_active_at_vertex : ∀k,vertex (normal (pivot.index k).val).val=bounds (pivot.index k).val
  active_covered : ∀i : S.indices,xi (normal i.val).val=bounds i.val→i∈Set.range pivot.index

include hCompact hPrim hCharts in
/-- At arbitrary feasible xi,choose a TRUE extreme point on the same
actual simultaneous active face. Retain complete active coverage in
the new output rather than assuming a convenient pivot family. -/
theorem exists_actual_boundary_pivots (xi : D→L[ℝ]ℝ) (hxi : xi∈P) :
    Nonempty (ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi) := by
  classical
  obtain ⟨p,hp,hAct⟩ := actual_active_supports_extend_to_original_vertex
    (actualOriginalNormalEvaluation Gamma normal) bounds P S xi hCompact hxi
  obtain ⟨A⟩ := hCharts p hp
  let f := actualSelectedIntegralBasisIndex Gamma normal bounds P S A.basis A.coordinates A.pairing
    p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim
  have hInj := actualSelectedIntegralBasisIndex_injective Gamma normal bounds P S A.basis A.coordinates A.pairing
    p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim
  have hVal := actualSelectedIntegralBasisIndex_value Gamma normal bounds P S A.basis A.coordinates A.pairing
    p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim
  let F : ActualOriginalNormalPivotData (n:=n) Gamma normal S.indices := ⟨A.basis,⟨f,hInj⟩,hVal⟩
  refine ⟨⟨F,p,hp,?_,?_⟩⟩
  · exact actualSelectedIntegralBasisIndex_active Gamma normal bounds P S A.basis A.coordinates A.pairing
      p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim
  · intro i hi
    have hpI : p (normal i.val).val=bounds i.val := hAct i.val i.property hi
    obtain ⟨k,hk⟩ := actual_vertex_active_support_exhaustion Gamma normal bounds P S A.basis A.coordinates A.pairing
      p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim i.val i.property hpI
    exact ⟨k,Subtype.ext hk⟩

def actualBoundaryPivots (xi : D→L[ℝ]ℝ) (hxi : xi∈P) :
    ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi :=
  Classical.choice (exists_actual_boundary_pivots Gamma normal bounds P S hCompact hPrim hCharts xi hxi)

variable {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
/-- Literal original nonpivot indices for the ACTUAL local pivot
family,not the previously fixed global choice. -/
abbrev ActualBoundaryNonpivot := {i : S.indices // i∉Set.range B.pivot.index}
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "E" => actualPivotIndexEquiv B.pivot.index
local notation "OrigN" => (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryNonpivot_strict (hxi : xi∈P) (i : NN) :
    xi (normal i.val.val).val<bounds i.val.val := by
  have h := (congrArg (fun T : Set (D→L[ℝ]ℝ)↦xi∈T) S.carrier).mp hxi
  exact lt_of_le_of_ne (h i.val.val i.val.property)
    (fun he↦i.property (B.active_covered i.val he))

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivot_matrix_value (k l : Fin n) :
    actualSelectedNormalCoordinates Gamma normal B.pivot.basis S.indices (E (Sum.inl k)) l=
      if k=l then 1 else 0 := by
  rw [actualPivotIndexEquiv_pivot]
  change B.pivot.basis.repr (normal (B.pivot.index k).val) l=_
  rw [B.pivot.normal_value]
  simp [Basis.repr_self,Finsupp.single_apply]

/-- Exact original WHOLE N identified with the local nonpivot phases
for THIS actual pivot family. No replacement subgroup is installed. -/
def actualBoundaryPivotKernelHomeomorph : OrigN≃ₜ*(NN→Circle) := by
  classical
  letI : Fintype NN := Fintype.ofFinite _
  exact (actualKernelBasisHomeomorph Gamma normal S.indices Z0 B.pivot.basis).trans
    (pivotKernelTorusHomeomorph (actualSelectedNormalCoordinates Gamma normal B.pivot.basis S.indices)
      E (actualBoundaryPivot_matrix_value Gamma normal bounds P S B))

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotKernelHomeomorph_value
    (g : OrigN) (i : NN) :
    actualBoundaryPivotKernelHomeomorph Gamma normal bounds Z0 P S B g i=g.val i.val := by
  change g.val (E (Sum.inr i))=g.val i.val
  rw [actualPivotIndexEquiv_free]

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotKernelHomeomorph_inverse_nonpivot (t : NN→Circle) (i : NN) :
    ((actualBoundaryPivotKernelHomeomorph Gamma normal bounds Z0 P S B).symm t).val i.val=t i := by
  rw [←actualBoundaryPivotKernelHomeomorph_value]
  exact congr_fun ((actualBoundaryPivotKernelHomeomorph Gamma normal bounds Z0 P S B).apply_symm_apply t) i
end CannasHarness.Chapter29ActualBoundaryPivotData
