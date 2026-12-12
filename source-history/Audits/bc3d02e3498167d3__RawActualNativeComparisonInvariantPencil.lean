import CannasHarness.Chapter28ActualNativeComparisonInvariantPencil

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualNativeComparisonInvariantPencil
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeComparisonInvariantPencil

abbrev P := ℝ×ℝ
local notation "Iₚ" => 𝓘(ℝ,P)
def identityPlane : PartialDiffeomorph Iₚ Iₚ P P ∞ :=
  (Diffeomorph.refl Iₚ P ∞).toPartialDiffeomorph

theorem identityPullback (A:Form P P 2) : Form.pullback (identityPlane:P→P) A=A := by
  funext x
  let d : P→L[ℝ]P := mfderiv Iₚ Iₚ (id:P→P) x
  have hd : d=ContinuousLinearMap.id ℝ P := mfderiv_id
  apply ContinuousAlternatingMap.ext
  intro v
  change A x (d ∘ v)=A x v
  apply congrArg (A x)
  funext i
  exact congrArg (fun a:P→L[ℝ]P↦a (v i)) hd

theorem raw_opposite_forms_middle_vanishes (A:Form P P 2) :
    actualNativeComparisonAffinePencil identityPlane A (-A) (1/2)=0 := by
  unfold actualNativeComparisonAffinePencil
  rw [identityPullback]
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change A x v+(1/2)*(-A x v-A x v)=0
  ring

theorem raw_closed_time_nondegeneracy_is_not_endpoint_test (η:SymplecticForm P P) :
    let Pₜ := actualNativeComparisonAffinePencil identityPlane η.form (-η.form)
    actualNativeComparisonPointRadicalZero (Pₜ 0) 0 ∧
    actualNativeComparisonPointRadicalZero (Pₜ 1) 0 ∧
      ¬ actualNativeComparisonPointRadicalZero (Pₜ (1/2)) 0 := by
  have hends := actualNativeComparisonAffinePencil_endpoints identityPlane η.form (-η.form)
  have hneg : actualNativeComparisonPointRadicalZero (-η.form) (0:P) := by
    intro u hu
    apply η.isSymplectic.2.2 (0:P) u
    intro v
    have hz := hu v
    change -Form.eval₂ η.form (0:P) u v=0 at hz
    exact neg_eq_zero.mp hz
  have h₀ : actualNativeComparisonPointRadicalZero η.form (0:P) := η.isSymplectic.2.2 (0:P)
  have h₁ : actualNativeComparisonPointRadicalZero (Form.pullback (E:=P) (identityPlane:P→P) (-η.form)) (0:P) := by
    rw [identityPullback]
    exact hneg
  refine ⟨hends.1.symm ▸ h₀,hends.2.symm ▸ h₁,?_⟩
  intro h
  rw [raw_opposite_forms_middle_vanishes] at h
  have hfail : ((1:ℝ),0)=(0:P) := h (1,0) (by intros; rfl)
  have : (1:ℝ)=0 := congrArg Prod.fst hfail
  exact one_ne_zero this

#print axioms actualFiniteSpaceOneFormDualEquiv
#print axioms actualNativeCoefficientRadicalZero_isOpen
#print axioms actualNativeComparisonAffinePencil_endpoints
#print axioms actualNativeComparisonAffinePencil_inChart
#print axioms actualNativeComparisonAffinePencil_jointSmooth
#print axioms actualNativeRadicalZero_comp
#print axioms actualNativeRadicalZero_inChart
#print axioms actualNativeComparisonPencilOpenLocus_open
#print axioms actualNativeComparisonPencilWindow_open
#print axioms actualNativeComparisonPencilWindow_mem_of_center
#print axioms actualNativeExterior_add_smul_at
#print axioms actualNativeComparisonAffinePencil_closed_at
#print axioms actualNativeComparisonAffinePencil_preserved
#print axioms exists_actualNativeInvariantComparisonPencilWindow
#print axioms raw_opposite_forms_middle_vanishes
#print axioms raw_closed_time_nondegeneracy_is_not_endpoint_test
end RawActualNativeComparisonInvariantPencil
