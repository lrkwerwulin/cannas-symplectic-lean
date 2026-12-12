import CannasHarness.Chapter30ActualPhaseFirstUpstairsSheet

/-! A truly G-saturated original Borel set pulls back to the
WHOLE phase product, not just a portion of one phase chart.
A single genuine split chart on its entire slice supplies
the actual product clock coordinates without another rescaling. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "Z" => (TD×KS)
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)

def actualCoareaSaturatedSlice (A : Set M) : Set X := W.slice ⁻¹' A

def actualCoareaSaturatedOriginalSet (A : Set M) : Prop :=
  ∀ g : G,∀ p∈A,ψ.action g p∈A

theorem actual_coarea_original_saturation_action_mem_iff (A : Set M)
    (hA : actualCoareaSaturatedOriginalSet (ψ:=ψ) A) (g : G) (p : M) :
    ψ.action g p∈A ↔ p∈A := by
  constructor
  · intro h
    have he := hA g⁻¹ (ψ.action g p) h
    rw [←ψ.mul,inv_mul_cancel,ψ.one] at he
    exact he
  · exact fun hp=>hA g p hp

theorem actual_coarea_original_saturated_complete_product (A : Set M)
    (hA : actualCoareaSaturatedOriginalSet (ψ:=ψ) A) :
    W.ambient ⁻¹' A = univ ×ˢ actualCoareaSaturatedSlice W A := by
  ext x
  change W.ambient x∈A ↔ _ ∧ W.slice x.2∈A
  simp only [W.ambient_apply,mem_univ,true_and]
  exact actual_coarea_original_saturation_action_mem_iff A hA x.1 (W.slice x.2)

variable (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)

def actualCoareaGroupSliceParam : OpenPartialHomeomorph (G×Z) (G×X) :=
  (OpenPartialHomeomorph.refl G).prod a.symm.toOpenPartialHomeomorph

def actualCoareaSaturatedCoordinates (A : Set M) : Set Z :=
  a.target ∩ a.symm ⁻¹' actualCoareaSaturatedSlice W A

omit [CommGroup G] [ChartedSpace D G] in
theorem actual_coarea_group_slice_param_source :
    (actualCoareaGroupSliceParam (G:=G) a).source = univ ×ˢ a.target := rfl

theorem actual_coarea_saturated_coordinates_image (A : Set M) :
    a.symm '' actualCoareaSaturatedCoordinates W a A =
      actualCoareaSaturatedSlice W A ∩ a.source := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.2,a.map_target hy.1⟩
  · rintro ⟨hx,hs⟩
    have he : a.symm (a x)=x := a.left_inv hs
    have hh : a.symm (a x)∈actualCoareaSaturatedSlice W A :=
      (congrArg (fun y : X=>y∈actualCoareaSaturatedSlice W A) he).mpr hx
    exact ⟨a x,⟨a.map_source hs,hh⟩,he⟩

omit [CommGroup G] [ChartedSpace D G] in
@[simp]
theorem actual_coarea_group_slice_param_apply (v : G×Z) :
    actualCoareaGroupSliceParam a v=(v.1,a.symm v.2) := rfl

/-- This image is a complete inverse image of the original A.
There is no assertion that any proper phase chart is complete. -/
theorem actual_coarea_saturated_split_full_inverse_image (A : Set M)
    (hA : actualCoareaSaturatedOriginalSet (ψ:=ψ) A)
    (hSplit : actualCoareaSaturatedSlice W A⊆a.source) :
    actualCoareaGroupSliceParam a '' (univ ×ˢ actualCoareaSaturatedCoordinates W a A) =
      W.ambient ⁻¹' A := by
  rw [actual_coarea_original_saturated_complete_product W A hA]
  ext v
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨mem_univ _,hy.2.2⟩
  · intro hv
    have hx := hSplit hv.2
    refine ⟨(v.1,a v.2),⟨mem_univ _,a.map_source hx,?_⟩,?_⟩
    · have he : a.symm (a v.2)=v.2 := a.left_inv hx
      exact (congrArg (fun y : X=>y∈actualCoareaSaturatedSlice W A) he).mpr hv.2
    · exact Prod.ext rfl (a.left_inv hx)

section Measure
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]

theorem actual_coarea_saturated_coordinates_borel (A : Set M) (hA : MeasurableSet A) :
    MeasurableSet (actualCoareaSaturatedCoordinates W a A) := by
  have hs : MeasurableSet (actualCoareaSaturatedSlice W A) := W.slice_smooth.continuous.measurable hA
  exact actual_coarea_partial_homeomorph_restricted_borel_preimage a.symm.toOpenPartialHomeomorph _ hs
end Measure

section Clock
variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
variable {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

include hμ hFirst in
theorem actual_coarea_group_slice_param_clock (v : G×Z)
    (hv : v.2∈a.target) :
    μ (W.ambient (actualCoareaGroupSliceParam a v)) = v.2.1 := by
  have h := congrFun (actual_original_phase_moment_factors ψ w μ hμ W.slice
    W.ambient W.projection_eq) (v.1,a.symm v.2)
  change μ (W.ambient (v.1,a.symm v.2)) = W.moment μ (a.symm v.2) at h
  exact h.trans (actual_coarea_split_moment_value a (W.moment μ) hFirst v.2 hv)

include hμ hFirst in
theorem actual_coarea_saturated_split_full_inverse_image_clock
    (A : Set M) (hA : actualCoareaSaturatedOriginalSet (ψ:=ψ) A)
    (hSplit : actualCoareaSaturatedSlice W A⊆a.source) (V : Set TD) :
    actualCoareaGroupSliceParam a '' (univ ×ˢ
      (actualCoareaSaturatedCoordinates W a A ∩ (Prod.fst : Z→TD) ⁻¹' V)) =
      (μ∘W.ambient) ⁻¹' V ∩ W.ambient ⁻¹' A := by
  let L := actualCoareaGroupSliceParam (G:=G) a
  let C := actualCoareaSaturatedCoordinates W a A
  have hFull := actual_coarea_saturated_split_full_inverse_image W a A hA hSplit
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,?_⟩
    · change μ (W.ambient (L y))∈V
      rw [actual_coarea_group_slice_param_clock W a μ hμ hFirst y hy.2.1.1]
      exact hy.2.2
    · rw [←hFull]
      exact ⟨y,⟨mem_univ _,hy.2.1⟩,rfl⟩
  · rintro ⟨hC,hP⟩
    rw [←hFull] at hP
    obtain ⟨y,hy,rfl⟩ := hP
    refine ⟨y,⟨mem_univ _,hy.2,?_⟩,rfl⟩
    change μ (W.ambient (L y))∈V at hC
    rw [actual_coarea_group_slice_param_clock W a μ hμ hFirst y hy.2.1] at hC
    exact hC
end Clock

#print axioms actual_coarea_original_saturated_complete_product
#print axioms actual_coarea_saturated_coordinates_image
#print axioms actual_coarea_saturated_split_full_inverse_image
#print axioms actual_coarea_saturated_coordinates_borel
#print axioms actual_coarea_group_slice_param_clock
#print axioms actual_coarea_saturated_split_full_inverse_image_clock
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
