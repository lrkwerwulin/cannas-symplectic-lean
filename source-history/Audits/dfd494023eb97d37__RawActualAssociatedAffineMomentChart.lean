import CannasHarness.Chapter28ActualAssociatedAffineMomentChart
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
open CannasHarness.Chapter28ActualAssociatedAffineMomentChart
namespace RawActualAssociatedAffineMomentChart

def actualOpenFiber : TopologicalSpace.Opens (ℝ×ℝ) :=
  ⟨{v|-1<v.1 ∧ v.1<1},(isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)⟩

theorem actualOpenFiber_zero : (0,0)∈actualOpenFiber := by
  change (-1:ℝ)<0 ∧ (0:ℝ)<1
  norm_num

abbrev O := ℝ×actualOpenFiber

def actualOpenTarget : Set O := {z | (-2:ℝ)<z.2.val.2}

theorem actualOpenTarget_open : IsOpen actualOpenTarget :=
  isOpen_lt continuous_const (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

def actualComparison : OpenPartialHomeomorph O O :=
  OpenPartialHomeomorph.ofSet _ actualOpenTarget_open

def actualProduct : O ≃ₜ O := Homeomorph.refl O

def actualOrbit (r:ℝ) : O := (r,⟨(0,0),actualOpenFiber_zero⟩)

def actualMoment (z:O) : ℝ := z.2.val.1+z.2.val.2^2

def actualAffine := actualAssociatedProductOrbitChart actualOpenFiber
  (⟨(0,0),actualOpenFiber_zero⟩ : (actualOpenFiber : Set (ℝ×ℝ)).Nonempty)
  actualProduct actualComparison

theorem actual_restricted_source_and_target :
    (3,0,2)∈actualAffine.source ∧
    (3,1,0)∉actualAffine.source ∧
    (3,0,-2)∉actualAffine.source ∧
    actualAffine.target=actualOpenTarget ∧
    actualMoment (actualAffine (3,0,2))=4 := by
  let hU : (actualOpenFiber : Set (ℝ×ℝ)).Nonempty := ⟨(0,0),actualOpenFiber_zero⟩
  have h02 : (0,2)∈actualOpenFiber := by
    change (-1:ℝ)<0∧(0:ℝ)<1
    norm_num
  refine ⟨?_,?_,?_,actualAssociatedProductOrbitChart_target actualOpenFiber hU _ _,?_⟩
  · apply (actualAssociatedProductOrbitChart_source_iff actualOpenFiber hU _ _ _).mpr
    refine ⟨h02,?_⟩
    change (-2:ℝ)<2
    norm_num
  · intro h
    obtain ⟨h10,_⟩ := (actualAssociatedProductOrbitChart_source_iff actualOpenFiber hU _ _ (3,1,0)).mp h
    exact lt_irrefl (1:ℝ) h10.2
  · intro h
    obtain ⟨_,hs⟩ := (actualAssociatedProductOrbitChart_source_iff actualOpenFiber hU _ _ (3,0,-2)).mp h
    exact lt_irrefl (-2:ℝ) hs
  · have he : actualAffine (3,0,2)=actualComparison (actualProduct (3,⟨(0,2),h02⟩)) :=
      actualAssociatedProductOrbitChart_apply actualOpenFiber hU actualProduct actualComparison (3,⟨(0,2),h02⟩)
    rw [he]
    change (0:ℝ)+2^2=4
    norm_num

theorem actual_representatives_supply_entire_zero_orbit :
    ∃ A:OpenPartialHomeomorph (ℝ×(ℝ×ℝ)) O,A.target=actualOpenTarget ∧
      (∀r:ℝ,(r,0,0)∈A.source ∧ A (r,0,0)=actualOrbit r) ∧
      (∀ z∈A.source,actualMoment (A z)-actualMoment (actualOrbit 0)=z.2.1+z.2.2^2) := by
  apply actualAssociatedAffineChart_of_representative actualOpenFiber actualOpenFiber_zero
    actualProduct actualComparison actualMoment (actualOrbit 0) actualOrbit id (fun w=>w^2)
  · intro r
    change (-2:ℝ)<0
    norm_num
  · intro r
    rfl
  · intro z hz
    change z.2.val.1+z.2.val.2^2-((0:ℝ)+0^2)=z.2.val.1+z.2.val.2^2
    simp

end RawActualAssociatedAffineMomentChart

#print axioms CannasHarness.Chapter28ActualAssociatedAffineMomentChart.actualAssociatedProductInclude_isOpenEmbedding
#print axioms CannasHarness.Chapter28ActualAssociatedAffineMomentChart.actualAssociatedProductOrbitChart_apply
#print axioms CannasHarness.Chapter28ActualAssociatedAffineMomentChart.actualAssociatedProductOrbitChart_source_iff
#print axioms CannasHarness.Chapter28ActualAssociatedAffineMomentChart.actualAssociatedProductOrbitChart_target
#print axioms CannasHarness.Chapter28ActualAssociatedAffineMomentChart.actualAssociatedAffineChart_of_representative
#print axioms RawActualAssociatedAffineMomentChart.actual_restricted_source_and_target
#print axioms RawActualAssociatedAffineMomentChart.actual_representatives_supply_entire_zero_orbit

