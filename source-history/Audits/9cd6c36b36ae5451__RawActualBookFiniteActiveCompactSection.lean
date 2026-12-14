import CannasHarness.Chapter28ActualBookFiniteActiveExtremeDirection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section

open Set Module
namespace RawActualBookFiniteActiveCompactSection
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookFiniteActiveHeight
open CannasHarness.Chapter28ActualBookFiniteActiveCompactSection
open CannasHarness.Chapter28ActualBookFiniteActiveExtremeDirection

local notation "K" => Fin 1
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
private def col : K → ℤ := fun _ ↦ 1
private def positiveProbe : V := ContinuousLinearMap.proj (0 : K)
private def carrier : Set V :=
  finiteHalfspacePolytope (fun _ : Unit ↦ realRow col) (fun _ ↦ 0) Finset.univ

private def actualA : ActualPrimitiveFacetPresentation K Unit carrier where
  indices := Finset.univ
  rows := fun _ ↦ col
  bounds := fun _ ↦ 0
  carrier := rfl
  witness := by
    intro i _
    refine ⟨positiveProbe,?_,?_⟩
    · norm_num [positiveProbe,realRow,col]
    · intro j _ hn
      exact (hn (Subsingleton.elim j i)).elim
  unitReadout := by
    intro i _
    refine ⟨fun _ ↦ 1,?_⟩
    simp [col]

private theorem actualOriginExtreme : (0 : V) ∈ carrier.extremePoints ℝ := by
  refine (mem_extremePoints_iff_left).mpr ⟨?_,?_⟩
  · intro i _
    change (0 : V) (realRow col) ≤ 0
    simp
  · intro x hx y hy ht
    obtain ⟨a,b,ha,hb,_,he⟩ := ht
    have hX : x (realRow col) ≤ 0 := hx () (Finset.mem_univ ())
    have hY : y (realRow col) ≤ 0 := hy () (Finset.mem_univ ())
    have hEval := congrArg (fun f : V ↦ f (realRow col)) he
    change a * x (realRow col) + b * y (realRow col) = 0 at hEval
    have hZ : x (realRow col) = 0 := by
      by_contra hne
      have hx' := mul_neg_of_pos_of_neg ha (lt_of_le_of_ne hX hne)
      have hy' := mul_nonpos_of_nonneg_of_nonpos hb.le hY
      linarith
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ K).ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change x (Pi.basisFun ℝ K 0) = 0
    have hBasis : Pi.basisFun ℝ K 0 = realRow col := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [realRow,col]
    exact hBasis.symm ▸ hZ

/-- The literal half-line itself is not assumed compact, but its
actual direction section at its true vertex is compact and has
an actual extreme point detected by the original inward test. -/
theorem raw_literal_halfline_true_vertex_compact_section :
    IsCompact (actualBookFiniteActiveSection actualA 0) ∧
      ∃ u ∈ (actualBookFiniteActiveSection actualA 0).extremePoints ℝ,
        0 < -u (realRow col) := by
  refine ⟨actualBookFiniteActiveSection_compact actualA 0 actualOriginExtreme,?_⟩
  let f := -(ContinuousLinearMap.apply ℝ ℝ (realRow col))
  have hD : -positiveProbe ∈ actualBookActiveDirectionCone actualA 0 := by
    intro i _
    change -positiveProbe (realRow col) ≤ 0
    norm_num [positiveProbe,realRow,col]
  have hf : 0 < f (-positiveProbe) := by
    change 0 < -((-positiveProbe) (realRow col))
    norm_num [positiveProbe,realRow,col]
  exact exists_actualBookActiveSection_extreme_positive actualA 0 actualOriginExtreme f _ hD hf

theorem raw_literal_strict_point_has_zero_active_height :
    -positiveProbe ∈ carrier ∧ ∀ d : V, actualBookFiniteActiveHeight actualA (-positiveProbe) d = 0 := by
  refine ⟨?_,?_⟩
  · intro i _
    change -positiveProbe (realRow col) ≤ 0
    norm_num [positiveProbe,realRow,col]
  · intro d
    have hI : actualBookActiveRows actualA (-positiveProbe) = ∅ := by
      ext i
      rw [mem_actualBookActiveRows]
      change i ∈ Finset.univ ∧ -positiveProbe (realRow col) = 0 ↔ i ∈ (∅ : Finset Unit)
      norm_num [positiveProbe,realRow,col]
    rw [actualBookFiniteActiveHeight_eval,hI,Finset.sum_empty]

#print axioms raw_literal_halfline_true_vertex_compact_section
#print axioms raw_literal_strict_point_has_zero_active_height
end RawActualBookFiniteActiveCompactSection
