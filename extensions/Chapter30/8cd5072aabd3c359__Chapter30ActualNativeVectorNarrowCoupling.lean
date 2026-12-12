import CannasHarness.Chapter30ActualVectorMoserEndpointPullback
import CannasHarness.Chapter30ActualNativeVectorCouplingForm

/-! The model on a smaller genuine moment product is the SAME
coupling construction, and the native inverse endpoint pulls the
original form to that model with the intended polarity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativeCompactFlow

section Model
variable {I F Z : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] {r c : ℝ}
local notation "Y" => I→ℝ
local notation "VB" => actualNativeVectorDomainBall Y
local notation "N" => Z×VB r
local notation "S" => Z×VB c
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IZ" => ModelWithCorners.prod IF IY

theorem actual_native_vector_moser_narrow_incl_mfderiv
    (hc : c≤r) (q : S) :
    (show (F×Y)→L[ℝ](F×Y) from mfderiv IH IH (actualNativeVectorMoserNarrowIncl hc) q)=
       ContinuousLinearMap.id ℝ (F×Y) := by
  let j : S→N := actualNativeVectorMoserNarrowIncl hc
  let T : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH j q
  have hj : MDifferentiableAt IZ IZ j q := by
    rw [←modelWithCornersSelf_prod]
    exact (actual_native_vector_moser_narrow_incl_smooth hc).mdifferentiableAt (by simp)
  have hF : (show (F×Y)→L[ℝ]F from mfderiv IZ IF ((Prod.fst : N→Z) ∘ j) q)=
      (ContinuousLinearMap.fst ℝ F Y).comp T := by
    have h := mfderiv_comp q mdifferentiableAt_fst hj
    rw [mfderiv_fst] at h
    exact h
  have hF' : (ContinuousLinearMap.fst ℝ F Y).comp T=ContinuousLinearMap.fst ℝ F Y :=
    hF.symm.trans (mfderiv_fst (x:=q))
  let a : N→Y := fun p => (p.2:Y)
  have ha : MDifferentiableAt IZ IY a (j q) :=
    (contMDiff_subtype_val.comp contMDiff_snd : ContMDiff IZ IY ∞ a).mdifferentiableAt (by simp)
  have hS : (show (F×Y)→L[ℝ] Y from mfderiv IZ IY (a ∘ j) q)=
      (ContinuousLinearMap.snd ℝ F Y).comp T := by
    have h := mfderiv_comp q ha hj
    rw [show (mfderiv IZ IY a (j q) : (F×Y)→L[ℝ]Y)=
      ContinuousLinearMap.snd ℝ F Y from actual_vector_band_clock_mfderiv (VB r) (j q)] at h
    exact h
  have hS' : (ContinuousLinearMap.snd ℝ F Y).comp T=ContinuousLinearMap.snd ℝ F Y :=
    hS.symm.trans (actual_vector_band_clock_mfderiv (VB c) q)
  apply ContinuousLinearMap.ext
  intro v
  change T v=v
  exact Prod.ext (congrArg (fun C : (F×Y)→L[ℝ]F => C v) hF')
    (congrArg (fun C : (F×Y)→L[ℝ]Y => C v) hS')

variable [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F]

theorem actual_native_vector_coupling_form_narrow
    (hc : c≤r) (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i,(α i).IsSmooth) :
    (Form.pullback (actualNativeVectorMoserNarrowIncl hc)
      (actualNativeVectorCouplingForm (A:=VB r) β α) : Form (F×Y) S 2)=
      actualNativeVectorCouplingForm (A:=VB c) β α := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v=![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  change Form.eval₂ (Form.pullback (actualNativeVectorMoserNarrowIncl hc)
      (actualNativeVectorCouplingForm (A:=VB r) β α) : Form (F×Y) S 2) p (v 0) (v 1)=
    Form.eval₂ (actualNativeVectorCouplingForm (A:=VB c) β α) p (v 0) (v 1)
  rw [actual_native_form_eval₂_pullback,actual_native_vector_moser_narrow_incl_mfderiv]
  change Form.eval₂ (actualNativeVectorCouplingForm (A:=VB r) β α)
      (actualNativeVectorMoserNarrowIncl hc p) (v 0) (v 1)=_
  rw [actual_native_vector_coupling_form_eval β α hα,actual_native_vector_coupling_form_eval β α hα]
  rfl
end Model

section Inverse
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

/-- Inversion of the actual pullback equality needs no symplectic
nondegeneracy assumptions or additional supplied inverses. -/
theorem actual_native_two_form_pullback_inverse
    (e : Diffeomorph IE IE M M ∞) (A B : Form E M 2)
    (h : (Form.pullback e B : Form E M 2)=A) :
    (Form.pullback e.symm A : Form E M 2)=B := by
  rw [←h,←actual_native_form_pullback_comp e.symm e e.symm.contMDiff e.contMDiff B]
  have he : (e : M→M) ∘ e.symm=id := funext e.apply_symm_apply
  rw [he]
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change B p (fun i => (show E→L[ℝ]E from mfderiv IE IE id p) (v i))=B p v
  rw [mfderiv_id]
  rfl
end Inverse

#print axioms actual_native_vector_moser_narrow_incl_mfderiv
#print axioms actual_native_vector_coupling_form_narrow
#print axioms actual_native_two_form_pullback_inverse
end CannasHarness.Smooth.Ch30BookCircle
