import CannasHarness.Chapter17ActualKodairaThurstonUnitDomain
import CannasHarness.Chapter17ActualKodairaThurstonCover
import Mathlib.Tactic.NormNum

/-! Independent RAW checks on the original orbit projection and an explicit
point where the order of the shear and the floor matters. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasRAW.Ch17ActualKodairaThurstonQuotient

def shearProbe : Phase := ![7/2,-13/4,5/2,-3/2]

private theorem probe0 : shearProbe 0 = (7/2 : ℝ) := rfl
private theorem probe1 : shearProbe 1 = (-13/4 : ℝ) := rfl
private theorem probe2 : shearProbe 2 = (5/2 : ℝ) := rfl
private theorem probe3 : shearProbe 3 = (-3/2 : ℝ) := rfl

theorem raw_floors_after_actual_shear :
    ktUnitBoxCode shearProbe = ⟨-3,1,2,-2⟩ ∧
      (printedGammaCoordinates (ktUnitBoxCode shearProbe) • shearProbe) =
        (![1/2,3/4,1/2,1/2] : Phase) ∧
      ktProjection (![1/2,3/4,1/2,1/2] : Phase) = ktProjection shearProbe := by
  have h0 : Int.floor (shearProbe 0) = 3 := Int.floor_eq_iff.mpr (by rw [probe0]; norm_num)
  have h2 : Int.floor (shearProbe 2) = 2 := Int.floor_eq_iff.mpr (by rw [probe2]; norm_num)
  have h3 : Int.floor (shearProbe 3) = -2 := Int.floor_eq_iff.mpr (by rw [probe3]; norm_num)
  have h1 : Int.floor (shearProbe 1+((-Int.floor (shearProbe 2) : ℤ) : ℝ)*shearProbe 3) = -1 :=
    Int.floor_eq_iff.mpr (by rw [h2,probe1,probe3]; norm_num)
  have hc : ktUnitBoxCode shearProbe = ⟨-3,1,2,-2⟩ := by
    apply Coordinates.ext
    · change -Int.floor (shearProbe 0) = -3
      rw [h0]
    · change -Int.floor (shearProbe 1+((-Int.floor (shearProbe 2) : ℤ) : ℝ)*shearProbe 3) = 1
      simp only [h1,neg_neg]
    · change -Int.floor (shearProbe 3) = 2
      simp only [h3,neg_neg]
    · change -Int.floor (shearProbe 2) = -2
      rw [h2]
  have hh : printedGammaCoordinates (ktUnitBoxCode shearProbe) • shearProbe =
      (![1/2,3/4,1/2,1/2] : Phase) := by
    rw [printedGammaCoordinates_smul,hc]
    funext i
    fin_cases i
    · change (7/2 : ℝ) + ((-3 : ℤ) : ℝ) = 1/2
      norm_num
    · change (-13/4 : ℝ) + ((1 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) * (-3/2) = 3/4
      norm_num
    · change (5/2 : ℝ) + ((-2 : ℤ) : ℝ) = 1/2
      norm_num
    · change (-3/2 : ℝ) + ((2 : ℤ) : ℝ) = 1/2
      norm_num
  exact ⟨hc,hh,hh ▸ ktProjection_smul (printedGammaCoordinates (ktUnitBoxCode shearProbe)) shearProbe⟩

theorem raw_actual_fourth_generator_separate_sheet :
    let g := printedLetter (3 : Fin 4)
    g • shearProbe = (![7/2,-19/4,7/2,-3/2] : Phase) ∧
      ktProjection (g • shearProbe) = ktProjection shearProbe ∧
      Disjoint ((g • ·) '' ktLocalCube shearProbe) (ktLocalCube shearProbe) := by
  let g := printedLetter (3 : Fin 4)
  have hg : g • shearProbe = (![7/2,-19/4,7/2,-3/2] : Phase) := by
    change printedGenerator (3 : Fin 4) shearProbe = _
    have h :
        printedGenerator (3 : Fin 4) shearProbe =
          ![shearProbe 0,shearProbe 1+shearProbe 3,shearProbe 2+1,shearProbe 3] :=
      printedGenerator_literal 3 shearProbe
    rw [h]
    funext i
    fin_cases i
    · exact probe0
    · change (-13/4 : ℝ) + (-3/2) = -19/4
      norm_num
    · change (5/2 : ℝ)+1 = 7/2
      norm_num
    · exact probe3
  have hne : g ≠ 1 := by
    intro h
    rw [h,one_smul] at hg
    have hr := congrFun hg (2 : Fin 4)
    change (5/2 : ℝ) = 7/2 at hr
    norm_num at hr
  have hd := ktCube_translates_pairwise_disjoint shearProbe hne
  exact ⟨hg,ktProjection_smul g shearProbe,by simpa using hd⟩

theorem raw_actual_cover_with_topological_fibers (q : ActualKTQuotient) :
    DiscreteTopology (ktProjection ⁻¹' ({q} : Set ActualKTQuotient)) ∧
      ∃ U : Set ActualKTQuotient, q ∈ U ∧ IsOpen U ∧ IsOpen (ktProjection ⁻¹' U) ∧
        ∃ e : (ktProjection ⁻¹' U : Set Phase) ≃ₜ U × (ktProjection ⁻¹' ({q} : Set ActualKTQuotient)),
          ∀ w, (e w).1.val = ktProjection w :=
  ⟨ktProjection_actualFiber_discrete q,ktProjection_has_actual_fiber_cover_windows q⟩

theorem raw_actual_compact_hausdorff_quotient :
    CompactSpace (Quotient (MulAction.orbitRel PrintedGamma Phase)) ∧
      T2Space (Quotient (MulAction.orbitRel PrintedGamma Phase)) ∧
      SecondCountableTopology (Quotient (MulAction.orbitRel PrintedGamma Phase)) :=
  ⟨actualKTQuotient_compact,actualKTQuotient_t2,actualKTQuotient_secondCountable⟩

#print axioms raw_floors_after_actual_shear
#print axioms raw_actual_fourth_generator_separate_sheet
#print axioms raw_actual_cover_with_topological_fibers
#print axioms raw_actual_compact_hausdorff_quotient

end CannasRAW.Ch17ActualKodairaThurstonQuotient
