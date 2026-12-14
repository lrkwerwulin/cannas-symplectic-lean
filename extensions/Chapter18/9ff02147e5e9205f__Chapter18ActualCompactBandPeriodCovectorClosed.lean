import CannasHarness.Chapter18ActualCompactBandPeriodTranslationSymplectic
import CannasHarness.Chapter18CompactPeriodCenteredCubeArithmetic

/-! The true period one-form is closed. Compare the variable actual
period translation with the fixed-time actual symplectic translation
at the same basepoint. Their horizontal terms cancel; the actual
mixed terms detect precisely the exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
section tensor
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem periodTwoTensor_add_first (ω₂ : V [⋀^Fin 2]→L[ℝ]ℝ) (u v w : V) :
    ω₂ ![u+v,w] = ω₂ ![u,w]+ω₂ ![v,w] := by
  let a : Fin 2 → V := ![0,w]
  have he (x : V) : Function.update a 0 x = ![x,w] := by
    funext i
    fin_cases i <;> simp [a,Function.update]
  have h := ω₂.toAlternatingMap.map_update_add a (0:Fin 2) u v
  rw [he,he,he] at h
  exact h

private theorem periodTwoTensor_swap (ω₂ : V [⋀^Fin 2]→L[ℝ]ℝ) (u v : V) :
    ω₂ ![u,v] = -ω₂ ![v,u] := by
  have he : (![v,u] : Fin 2→V) ∘ Equiv.swap (0:Fin 2) 1 = ![u,v] := by
    funext i
    fin_cases i <;> simp [Function.comp_apply]
  have h := ω₂.toAlternatingMap.map_swap (![v,u] : Fin 2→V) (by decide : (0:Fin 2) ≠ 1)
  rw [he] at h
  exact h

private theorem periodTwoTensor_add_second (ω₂ : V [⋀^Fin 2]→L[ℝ]ℝ) (u v w : V) :
    ω₂ ![u,v+w] = ω₂ ![u,v]+ω₂ ![u,w] := by
  rw [periodTwoTensor_swap ω₂ u (v+w),periodTwoTensor_add_first,neg_add,
    ←periodTwoTensor_swap ω₂ u v,←periodTwoTensor_swap ω₂ u w]

end tensor

variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "Cov" => (Y→L[ℝ]ℝ)
local notation "One" => (Y [⋀^Fin 1]→L[ℝ]ℝ)

def originalPeriodPoincareCovectorMap (n : ℕ) :
    (Fin n→ℝ)→L[ℝ]((Fin n→ℝ)→L[ℝ]ℝ) :=
  periodFrameCLM (fun i : Fin n => ContinuousLinearMap.proj (R := ℝ) i)

def originalPeriodPoincareCovector (ρ : Y→Y) (b : Y) : Cov :=
  originalPeriodPoincareCovectorMap n (ρ b)

theorem originalPeriodPoincareCovectorMap_eval (u v : Y) :
    originalPeriodPoincareCovectorMap n u v = ∑ i : Fin n, u i*v i := by
  unfold originalPeriodPoincareCovectorMap
  rw [periodFrameCLM_apply]
  simp only [sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

theorem originalPeriodPoincareCovector_smooth {ρ : Y→Y} {S : Set Y}
    (hρ : ContDiffOn ℝ ∞ ρ S) : ContDiffOn ℝ ∞ (originalPeriodPoincareCovector ρ) S :=
  (originalPeriodPoincareCovectorMap n).contDiff.comp_contDiffOn hρ

private def periodCovectorToOne : Cov →L[ℝ] One :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1) : Cov ≃ₗᵢ[ℝ] One).toLinearIsometry.toContinuousLinearMap

def originalPeriodPoincareOneForm (ρ : Y→Y) (b : Y) : One :=
  periodCovectorToOne (originalPeriodPoincareCovector ρ b)

theorem originalPeriodPoincareOneForm_eval (ρ : Y→Y) (b u : Y) :
    originalPeriodPoincareOneForm ρ b ![u] = originalPeriodPoincareCovector ρ b u := rfl

theorem symmetric_period_covector_implies_closed_one_form (ρ : Y→Y) (b : Y)
    (hα : DifferentiableAt ℝ (originalPeriodPoincareCovector ρ) b)
    (hSym : ∀ u v : Y, fderiv ℝ (originalPeriodPoincareCovector ρ) b u v =
      fderiv ℝ (originalPeriodPoincareCovector ρ) b v u) :
    extDeriv (originalPeriodPoincareOneForm ρ) b = 0 := by
  let α := originalPeriodPoincareCovector ρ
  let A := originalPeriodPoincareOneForm ρ
  have hA : DifferentiableAt ℝ A b := (periodCovectorToOne (n := n)).differentiableAt.comp b hα
  have hEval (v : Y) : (fun x => A x ![v]) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ α :=
    funext (fun x => originalPeriodPoincareOneForm_eval ρ x v)
  have hStep (u v : Y) : fderiv ℝ (fun x => A x ![v]) b u = fderiv ℝ α b u v := by
    rw [hEval v]
    exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp b hα.hasFDerivAt).fderiv u
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w = ![w 0,w 1] := by funext j; fin_cases j <;> rfl
  let u := w 0
  let v := w 1
  change extDeriv A b w = (0:ℝ)
  conv_lhs => rw [hw]
  change extDeriv A b ![u,v] = (0:ℝ)
  rw [extDeriv_apply hA,Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth (![u,v] : Fin 2→Y) = ![v] := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth (![u,v] : Fin 2→Y) = ![u] := by
    funext i
    fin_cases i
    rfl
  simp only [h0,h1,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_smul,neg_smul,hStep]
  rw [show fderiv ℝ α b u v = fderiv ℝ α b v u from hSym u v,add_neg_cancel]

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- An arbitrary genuine smooth period family on the actual compact
band produces a closed period one-form with the book's original sign. -/
theorem actual_compact_true_period_covector_symmetric {c : Y}
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    (S : Opens Y) (hSC : (S : Set Y) ⊆ C) (hSS : (S : Set Y) ⊆ D.actualNearbyLevelSectionDomain p)
    (ρ : Y→Y) (hρ : ContDiffOn ℝ ∞ ρ (S : Set Y))
    (hRet : ∀ b∈S, H.actualAmbientJointEndpoint (ρ b) (D.actualNearbyLevelSection p b) =
        D.actualNearbyLevelSection p b)
    (b : Y) (hb : b∈S) (u v : Y) :
    fderiv ℝ (originalPeriodPoincareCovector ρ) b u v =
      fderiv ℝ (originalPeriodPoincareCovector ρ) b v u := by
  let z : Y×Y := (b,0)
  let z' : Y×Y := (b,ρ b)
  let Ω := H.actualBaseTimeSymplecticPullback D p
  let dρ := fderiv ℝ ρ b
  have hρD := (hρ.contDiffAt (S.isOpen.mem_nhds hb)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hz : z∈H.actualBaseTimeDomain D p C := ⟨hSS hb,hSC hb⟩
  have hz' : z'∈H.actualBaseTimeDomain D p C := hz
  have hvary := H.actualBaseTimeSymplecticPullback_true_variable_period_translation
    D p C hC S hSC hSS ρ hρ hRet z hb
  have hconst := H.actualBaseTimeSymplecticPullback_constant_time_translation D p C hC z hz (ρ b)
  change Ω (z.1,z.2+ρ b) = Ω z at hconst
  have ht : actualBaseTimeShift ρ z = z' := by simp [actualBaseTimeShift,z,z']
  have hCst : Ω z' = Ω z := by
    change Ω (b,ρ b) = Ω (b,0)
    change Ω (b,(0:Y)+ρ b) = Ω (b,0) at hconst
    rwa [zero_add] at hconst
  have hAct : Form.eval₂ (Form.pullback (actualBaseTimeShift ρ) Ω) z (u,(0:Y)) (v,(0:Y)) =
      Form.eval₂ Ω z (u,(0:Y)) (v,(0:Y)) := congrArg
    (fun W : (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ => W ![(u,0),(v,0)]) hvary
  rw [actualCompactPeriod_pullback_eval₂,
    actualBaseTimeShift_mfderiv_apply ρ z (u,0) hρD,actualBaseTimeShift_mfderiv_apply ρ z (v,0) hρD] at hAct
  change Ω (actualBaseTimeShift ρ z) ![(u,0+dρ u),(v,0+dρ v)] = Ω z ![(u,0),(v,0)] at hAct
  rw [ht] at hAct
  change Ω z' ![(u,0+dρ u),(v,0+dρ v)] = Ω z ![(u,0),(v,0)] at hAct
  simp only [zero_add] at hAct
  let W : (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ := Ω z'
  let W₀ : (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ := Ω z
  have hW : W = W₀ := hCst
  have hPair : W ![(u,dρ u),(v,dρ v)] = W₀ ![(u,0),(v,0)] := hAct
  have hu : (u,dρ u) = (u,0)+(0,dρ u) := Prod.ext (add_zero _).symm (zero_add _).symm
  have hv : (v,dρ v) = (v,0)+(0,dρ v) := Prod.ext (add_zero _).symm (zero_add _).symm
  rw [hu,hv,periodTwoTensor_add_first W,periodTwoTensor_add_second W,
    periodTwoTensor_add_second W,periodTwoTensor_swap W (u,0) (0,dρ v)] at hPair
  have hMix (a : Y) (x : Y×Y) : W ![(0,a),x] = ∑ i : Fin n, a i*x.1 i :=
    H.actualBaseTimeSymplecticPullback_mixed D p C hC z' hz' a x
  rw [hMix (dρ v) (u,0),hMix (dρ u) (v,0),hMix (dρ u) (0,dρ v),hW] at hPair
  change W₀ ![(u,0),(v,0)] + -(∑ i : Fin n, dρ v i * u i) +
      ((∑ i : Fin n, dρ u i * v i) + (∑ i : Fin n, dρ u i * (0:ℝ))) =
        W₀ ![(u,0),(v,0)] at hPair
  simp only [mul_zero,Finset.sum_const_zero,add_zero] at hPair
  have hTarget : fderiv ℝ (originalPeriodPoincareCovector ρ) b =
      (originalPeriodPoincareCovectorMap n).comp dρ :=
    ((originalPeriodPoincareCovectorMap n).hasFDerivAt.comp b hρD.hasFDerivAt).fderiv
  rw [hTarget]
  change originalPeriodPoincareCovectorMap n (dρ u) v =
    originalPeriodPoincareCovectorMap n (dρ v) u
  rw [originalPeriodPoincareCovectorMap_eval,originalPeriodPoincareCovectorMap_eval]
  linarith

theorem actual_compact_true_period_one_form_closed {c : Y}
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    (S : Opens Y) (hSC : (S : Set Y) ⊆ C) (hSS : (S : Set Y) ⊆ D.actualNearbyLevelSectionDomain p)
    (ρ : Y→Y) (hρ : ContDiffOn ℝ ∞ ρ (S : Set Y))
    (hRet : ∀ b∈S, H.actualAmbientJointEndpoint (ρ b) (D.actualNearbyLevelSection p b) =
        D.actualNearbyLevelSection p b)
    (b : Y) (hb : b∈S) : extDeriv (originalPeriodPoincareOneForm ρ) b=0 :=
  symmetric_period_covector_implies_closed_one_form ρ b
    (((originalPeriodPoincareCovector_smooth hρ).contDiffAt (S.isOpen.mem_nhds hb)).differentiableAt (by simp))
    (H.actual_compact_true_period_covector_symmetric D p C hC S hSC hSS ρ hρ hRet b hb)

end ActualJointHamiltonianData

#print axioms originalPeriodPoincareCovectorMap_eval
#print axioms symmetric_period_covector_implies_closed_one_form
#print axioms ActualJointHamiltonianData.actual_compact_true_period_covector_symmetric
#print axioms ActualJointHamiltonianData.actual_compact_true_period_one_form_closed
end CannasHarness.Smooth.Ch18JointRegular
