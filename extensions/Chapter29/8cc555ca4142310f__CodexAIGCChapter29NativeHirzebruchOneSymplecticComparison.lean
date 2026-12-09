import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneHopfDescent
import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneEmbedded
import CannasHarness.CodexAIGCChapter29NativeHirzebruchOnePivotCurvature
import CannasHarness.CodexAIGCChapter29NativeHirzebruchZeroProductForms

/-! Exact global comparison for Homework 22.3 on the actual original
degree-one reduction. The independently defined Hopf curvature
forms of CP² and CP¹ are restricted through the incidence maps. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open Set Topology
open scoped Manifold ContDiff BigOperators
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth

local notation "V" => HirzPivotParams
local notation "Iₚ" => 𝓘(ℝ,V)
local notation "Iₕ" n => 𝓘(ℝ,HopfAffine n)
local notation "Iₐ" => ModelWithCorners.prod (Iₕ 2) (Iₕ 1)

def hirzOneIncidenceFst (p : HirzOneIncidence) : HopfProjective 2 := p.val.1
def hirzOneIncidenceSnd (p : HirzOneIncidence) : HopfProjective 1 := p.val.2

theorem hirzOneIncidenceFst_contMDiff : ContMDiff Iₚ (Iₕ 2) ∞ hirzOneIncidenceFst := by
  have h : ContMDiff Iₐ (Iₕ 2) ∞
      (Prod.fst : HopfProjective 2 × HopfProjective 1 → HopfProjective 2) := contMDiff_fst
  exact h.comp hirzBlowupInclusion_contMDiff

theorem hirzOneIncidenceSnd_contMDiff : ContMDiff Iₚ (Iₕ 1) ∞ hirzOneIncidenceSnd := by
  have h : ContMDiff Iₐ (Iₕ 1) ∞
      (Prod.snd : HopfProjective 2 × HopfProjective 1 → HopfProjective 1) := contMDiff_snd
  exact h.comp hirzBlowupInclusion_contMDiff

/-- Restriction to the independent incidence model of the sum of
the two half-normalized standard Hopf curvature forms. -/
def hirzOneIncidenceCurvatureForm : Form V HirzOneIncidence 2 :=
  Form.pullback (E := V) hirzOneIncidenceFst (hirzHopfProjectiveCurvature 2) +
  Form.pullback (E := V) hirzOneIncidenceSnd (hirzHopfProjectiveCurvature 1)

/-- The actual diffeomorphism of the original Hamiltonian quotient
preserves the exact independent incidence curvature sum, without
a hidden scalar, sign, or change of the moment coordinates. -/
theorem hirzOneIncidence_pullback_form :
    Form.pullback (E := V) hirzOneIncidenceHomeomorph hirzOneIncidenceCurvatureForm =
      hirzIntrinsicReducedForm 1 := by
  apply hirzForms_eq_of_pivot_pullbacks 1
  intro i j
  let s := hirzPivotClass 1 i j
  let H := hirzOneIncidenceHomeomorph
  let f := H ∘ s
  let F := hirzOneIncidenceFst ∘ f
  let G := hirzOneIncidenceSnd ∘ f
  have hs := (hirzPivotClass_contMDiff 1 i j).mdifferentiable (by simp)
  have hH := hirzOneIncidenceHomeomorph_contMDiff.mdifferentiable (by simp)
  have hf := hH.comp hs
  have hF : ContMDiff Iₚ (Iₕ 2) ∞ F :=
    hirzOneIncidenceFst_contMDiff.comp (hirzOneIncidenceHomeomorph_contMDiff.comp
      (hirzPivotClass_contMDiff 1 i j))
  have hG : ContMDiff Iₚ (Iₕ 1) ∞ G :=
    hirzOneIncidenceSnd_contMDiff.comp (hirzOneIncidenceHomeomorph_contMDiff.comp
      (hirzPivotClass_contMDiff 1 i j))
  have hX (x : V) : Projectivization.mk ℂ _ (hirzOneUnitPivotX_ne_zero i j x) = F x :=
    (congrArg Prod.fst (hirzOneIncidence_pivot_lifts i j x)).symm
  have hV (x : V) : Projectivization.mk ℂ _ (hirzOneUnitPivotV_ne_zero i x) = G x :=
    (congrArg Prod.snd (hirzOneIncidence_pivot_lifts i j x)).symm
  have hvUnit (x : V) : (∑ l : Fin 2, Complex.normSq (hirzOneUnitPivotV i x l)) = 1 := by
    rw [Fin.sum_univ_two]
    exact hirzOneUnitPivotV_unit i x
  have eF : Form.pullback (E := V) F (hirzHopfProjectiveCurvature 2) =
      Form.pullback (E := V) (hirzOneUnitPivotX i j) (hirzComplexCurvature 2) := by
    funext x
    exact hirzHopfProjectiveCurvature_pullback_lift 2 F (hirzOneUnitPivotX i j) x (hF x)
      ((hirzOneUnitPivotX_contDiff i j).differentiable (by simp) x)
      (hirzOneUnitPivotX_ne_zero i j) (hirzOneUnitPivotX_unit i j) hX
  have eG : Form.pullback (E := V) G (hirzHopfProjectiveCurvature 1) =
      Form.pullback (E := V) (hirzOneUnitPivotV i) (hirzComplexCurvature 1) := by
    funext x
    exact hirzHopfProjectiveCurvature_pullback_lift 1 G (hirzOneUnitPivotV i) x (hG x)
      ((hirzOneUnitPivotV_contDiff i).differentiable (by simp) x)
      (hirzOneUnitPivotV_ne_zero i) hvUnit hV
  change Form.pullback (E := V) s (Form.pullback (E := V) H hirzOneIncidenceCurvatureForm) =
    Form.pullback (E := V) s (hirzIntrinsicReducedForm 1)
  rw [← hopfForm_pullback_comp s H hirzOneIncidenceCurvatureForm hs hH]
  change Form.pullback (E := V) f hirzOneIncidenceCurvatureForm = _
  rw [hirzOneIncidenceCurvatureForm,hirzTwoForms_pullback_add,
    ← hopfForm_pullback_comp f hirzOneIncidenceFst _ hf
      (hirzOneIncidenceFst_contMDiff.mdifferentiable (by simp)),
    ← hopfForm_pullback_comp f hirzOneIncidenceSnd _ hf
      (hirzOneIncidenceSnd_contMDiff.mdifferentiable (by simp))]
  change Form.pullback (E := V) F (hirzHopfProjectiveCurvature 2) +
    Form.pullback (E := V) G (hirzHopfProjectiveCurvature 1) = _
  rw [eF,eG]
  exact (hirzOneIntrinsic_pivot_curvature i j).symm

end CannasHarness.Delzant.Ch29Hirzebruch
