import CannasHarness.Chapter28ActualStockCharacterIntegerMatrix
import CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualFaithfulFullMarkConnected
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockCharacterIntegerMatrix
open CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I K H : Type} [Fintype I] [Fintype K] [Group H]
local notation "D" => CircleProductModel I
local notation "T" => (I→Circle)
local instance phaseDomainAtlas : ChartedSpace D T := standardCircleProductChartedSpace I

/-- The true restriction of an individual full-group character to
the given embedded stock phase block. The full group is not
assigned any artificial Lie atlas. -/
def actualFullPhaseCharacter (F : H→*(K→Circle)) (l : T→*H) (k : K) : T→*Circle where
  toFun a := F (l a) k
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' a b := by rw [map_mul,map_mul]; rfl

/-- An injective SAME-RANK smooth restriction of the faithful full
phase map already fills the complete character torus. Therefore
the marked stock block exhausts the FULL group, including any
hypothetical additional finite or disconnected components. No
smooth atlas, derivative isomorphism, or connectedness of H is
assumed. -/
theorem actualFaithfulFullMark_surjective [DecidableEq I]
    (F : H→*(K→Circle)) (l : T→*H) (hF : Injective F) (hl : Injective l)
    (hdim : Fintype.card I=Fintype.card K)
    (hSmooth : ∀ k : K,ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℂ) ∞ (fun a:T↦(F (l a) k:ℂ))) :
    Surjective l := by
  let χ : K→T→*Circle := actualFullPhaseCharacter F l
  obtain ⟨A,_hJet,hPhase⟩ := actualStockCharacters_have_native_integer_matrix χ hSmooth
  have he (a:T) : F (l a)=integerTorusHom A a := funext (fun k↦hPhase k a)
  have hi : Injective (integerTorusHom A) := by
    intro a b h
    exact hl (hF ((he a).trans (h.trans (he b).symm)))
  let C := actualCharacterMatrixRealLinear A
  have hLin : Injective C := actualFaithfulIntegerTorus_real_injective A hi
  have hR : finrank ℝ (I→ℝ)=finrank ℝ (K→ℝ) := by simpa using hdim
  have hCS : Surjective C := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hR).mp hLin
  intro x
  obtain ⟨y,hy⟩ := markedPeriodization_surjective (F x)
  obtain ⟨z,hz⟩ := hCS y
  refine ⟨actualTorusPeriodization z,hF ?_⟩
  calc
    F (l (actualTorusPeriodization z))=integerTorusHom A (actualTorusPeriodization z) := he _
    _=actualTorusPeriodization (C z) := actualCharacterMatrix_periodization A z
    _=F x := (congrArg actualTorusPeriodization hz).trans hy

/-- When the actual phase inclusion is continuous, the same
full group is connected; no connected-component equality is
smuggled into its definition. -/
theorem actualFaithfulFullMark_connected [DecidableEq I] [TopologicalSpace H]
    (F : H→*(K→Circle)) (l : T→*H) (hF : Injective F) (hl : Injective l)
    (hdim : Fintype.card I=Fintype.card K) (hC : Continuous l)
    (hSmooth : ∀ k : K,ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℂ) ∞ (fun a:T↦(F (l a) k:ℂ))) :
    IsConnected (univ:Set H) := by
  have h := isConnected_range hC
  rwa [Set.range_eq_univ.mpr (actualFaithfulFullMark_surjective F l hF hl hdim hSmooth)] at h

end CannasHarness.Chapter28ActualFaithfulFullMarkConnected
