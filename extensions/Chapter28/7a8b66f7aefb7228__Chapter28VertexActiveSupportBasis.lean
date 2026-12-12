import CannasHarness.Chapter28SelectedIntegralSurjectivity

/-! Every selected support active at the original vertex, not merely
a basis sublist, is identified with the same full integral basis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28FiniteHalfspacesVertices
open CannasHarness.Chapter28OrthantSelectedSupports
open CannasHarness.Chapter28SelectedIntegralSurjectivity
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype J] [DecidableEq J]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (S : ActualIrredundantHalfspaceSelection L c P)
  (C : V≃L[ℝ](J→ℝ)) (p : V) (U : Set V) (hU : IsOpen U) (hpU : p∈U)
  (hGerm : ∀x∈U,x∈P ↔ ∀j,C (x-p) j≤0)

include hU hpU hGerm in
/-- If a selected original support is one coordinate normal, it is
active at the vertex. Otherwise the actual coordinate-facet support
makes it redundant, contradicting the selected violation witness. -/
theorem actual_selected_coordinate_support_active (i : I) (hi : i∈S.indices)
    (j : J) (hLi : ∀x,L i x=C x j) : L i p=c i := by
  obtain ⟨k,hk,hkp,a,ha,hkFormula⟩ := actual_coordinate_facet_has_selected_support
    L c P S C p U hU hpU hGerm j
  by_cases hik : i=k
  · simpa only [hik] using hkp
  have hpP := orthant_vertex_feasible P C p U hpU hGerm
  have hpLe : L i p≤c i := by rw [S.carrier] at hpP;exact hpP i hi
  obtain ⟨w,hw,hiw⟩ := S.independent_violation i hi
  have hkw := hw k hk (Ne.symm hik)
  have hLp : c k=a*L i p := by rw [← hkp,hkFormula,hLi]
  have hLw : L k w=a*L i w := by rw [hkFormula,hLi]
  rw [hLp,hLw] at hkw
  nlinarith

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (carrier : Set (D→L[ℝ]ℝ))
  (T : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds carrier)
  (B : Basis J ℤ Gamma) (coords : (D→L[ℝ]ℝ)≃L[ℝ](J→ℝ))
  (hCoords : ∀j x,x (B j).val=coords x j)
  (vertex : D→L[ℝ]ℝ) (neighborhood : Set (D→L[ℝ]ℝ))
  (hOpen : IsOpen neighborhood) (hVertex : vertex∈neighborhood)
  (hCone : ∀x∈neighborhood,x∈carrier ↔ ∀j,coords (x-vertex) j≤0)
  (hPrim : ∀i∈T.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)

/-- Membership-preserving active index set in the original finite list. -/
def actualActiveSupportIndices (s : Finset I) (q : D→L[ℝ]ℝ) : Finset I := by
  classical
  exact s.filter (fun i ↦ q (normal i).val=bounds i)

omit [FiniteDimensional ℝ D] in
theorem mem_actualActiveSupportIndices (s : Finset I) (q : D→L[ℝ]ℝ) (i : I) :
    i∈actualActiveSupportIndices Gamma normal bounds s q ↔ i∈s ∧ q (normal i).val=bounds i := by
  classical
  exact Finset.mem_filter

include hCoords hOpen hVertex hCone hPrim in
theorem actualSelectedIntegralBasisIndex_active (j : J) :
    vertex (normal (actualSelectedIntegralBasisIndex Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j).val).val=
    bounds (actualSelectedIntegralBasisIndex Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j).val := by
  let b := actualSelectedIntegralBasisIndex Gamma normal bounds carrier T B coords hCoords
    vertex neighborhood hOpen hVertex hCone hPrim j
  have hv := actualSelectedIntegralBasisIndex_value Gamma normal bounds carrier T B coords hCoords
    vertex neighborhood hOpen hVertex hCone hPrim j
  have hLi (x : D→L[ℝ]ℝ) : actualOriginalNormalEvaluation Gamma normal b.val x=coords x j := by
    change x (normal b.val).val=coords x j
    rw [hv,hCoords]
  exact actual_selected_coordinate_support_active (actualOriginalNormalEvaluation Gamma normal)
    bounds carrier T coords vertex neighborhood hOpen hVertex hCone b.val b.property j hLi

include hCoords hOpen hVertex hCone hPrim in
/-- Exhaustion of ALL original selected active indices at the vertex.
If an extra active support existed, its selected violation point would
satisfy every coordinate support; a genuine inward small ray would
then violate that same extra support inside the actual carrier germ. -/
theorem actual_vertex_active_support_exhaustion (i : I) (hi : i∈T.indices)
    (ha : vertex (normal i).val=bounds i) :
    ∃j : J,(actualSelectedIntegralBasisIndex Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j).val=i := by
  classical
  by_contra hn
  obtain ⟨w,hw,hwi⟩ := T.independent_violation i hi
  have hInward (j : J) : coords (w-vertex) j≤0 := by
    let b := actualSelectedIntegralBasisIndex Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j
    have hneq : b.val≠i := fun he ↦ hn ⟨j,he⟩
    have hle := hw b.val b.property hneq
    have hval := actualSelectedIntegralBasisIndex_value Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j
    have hact := actualSelectedIntegralBasisIndex_active Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j
    change w (normal b.val).val≤bounds b.val at hle
    change vertex (normal b.val).val=bounds b.val at hact
    rw [← hact,hval] at hle
    rw [← hCoords,sub_apply]
    exact sub_nonpos.mpr hle
  obtain ⟨t,ht,hzU⟩ := actual_positive_ray_in_open neighborhood hOpen vertex hVertex (w-vertex)
  have hzP : vertex+t•(w-vertex)∈carrier := by
    apply (hCone _ hzU).mpr
    intro j
    simp only [add_sub_cancel_left,map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (hInward j)
  have hz := (show ∀k∈T.indices,actualOriginalNormalEvaluation Gamma normal k
      (vertex+t•(w-vertex))≤bounds k by
    simpa only [T.carrier,selectedHalfspaceCarrier,mem_setOf_eq] using hzP) i hi
  change (vertex+t•(w-vertex)) (normal i).val≤bounds i at hz
  change bounds i<w (normal i).val at hwi
  simp only [add_apply,smul_apply,sub_apply,smul_eq_mul,ha] at hz
  nlinarith

include hCoords hOpen hVertex hCone hPrim in
/-- Equality, not just containment, of the actual selected active set
with the constructed integral-basis index range. -/
theorem actual_vertex_active_support_iff (i : I) :
    i∈actualActiveSupportIndices Gamma normal bounds T.indices vertex ↔
    ∃j : J,(actualSelectedIntegralBasisIndex Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j).val=i := by
  rw [mem_actualActiveSupportIndices]
  constructor
  · rintro ⟨hi,ha⟩
    exact actual_vertex_active_support_exhaustion Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim i hi ha
  · rintro ⟨j,hj⟩
    have hm := (actualSelectedIntegralBasisIndex Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j).property
    have ha := actualSelectedIntegralBasisIndex_active Gamma normal bounds carrier T B coords hCoords
      vertex neighborhood hOpen hVertex hCone hPrim j
    exact ⟨hj ▸ hm,hj ▸ ha⟩

end CannasHarness.Chapter28VertexActiveSupportBasis
