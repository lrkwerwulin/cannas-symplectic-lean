import CannasHarness.Chapter18ActualCompactBandPhasePrimitiveCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exact exterior derivative of the authentic phase primitive in the
authentic action coframe. Every second derivative of the action is
included and cancels only by symmetry of the real Hessian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ}
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)

private theorem actualPhaseOneForm_extDeriv_eval (A : Y→A₁) (b : Y)
    (hA : DifferentiableAt ℝ A b) (u w : Y) :
    extDeriv A b ![u,w] =
      fderiv ℝ (fun x => A x ![w]) b u - fderiv ℝ (fun x => A x ![u]) b w := by
  have h0 : (0:Fin 2).removeNth (![u,w] : Fin 2→Y) = ![w] := by
    funext j
    fin_cases j
    rfl
  have h1 : (1:Fin 2).removeNth (![u,w] : Fin 2→Y) = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [extDeriv_apply hA,Fin.sum_univ_two]
  simp only [h0,h1,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_smul,neg_smul,sub_eq_add_neg]

theorem actualPhaseTranslationFromActionChart_exterior_eq (e : PartialDiffeomorph IY IY Y Y ∞)
    (A : Y→A₁) {V : Set Y} (hV : IsOpen V) (hVS : V⊆e.source)
    (hA : ContDiffOn ℝ ∞ A V) (b : Y) (hb : b∈V) (u w : Y) :
    extDeriv A b ![u,w] =
      let γ := actualPhaseTranslationFromActionChart e A
      ∑ i : Fin n, (fderiv ℝ (fun x => γ x i) b u * fderiv ℝ (fun x => e x i) b w -
        fderiv ℝ (fun x => γ x i) b w * fderiv ℝ (fun x => e x i) b u) := by
  let γ := actualPhaseTranslationFromActionChart e A
  let I : Fin n→Y→ℝ := fun i x => e x i
  let g : Fin n→Y→ℝ := fun i x => γ x i
  let B : Fin n → Y → (Y→L[ℝ]ℝ) := fun i => fderiv ℝ (I i)
  have hg := actualPhaseTranslationFromActionChart_smoothOn e A hVS hA
  have hI : ContDiffOn ℝ ∞ (e : Y→Y) V := (contMDiffOn_iff_contDiffOn.mp e.contMDiffOn_toFun).mono hVS
  have hπ (i : Fin n) : ContDiffAt ℝ ∞ (fun z : Y => z i) (e b) :=
    ((ContinuousLinearMap.proj i : Y→L[ℝ]ℝ).contDiff.contDiffAt)
  have hIS (i : Fin n) : ContDiffAt ℝ ∞ (I i) b :=
    (hπ i).comp b (hI.contDiffAt (hV.mem_nhds hb))
  have hgD (i : Fin n) : DifferentiableAt ℝ (g i) b :=
    ((contDiffOn_pi.mp hg i).contDiffAt (hV.mem_nhds hb)).differentiableAt (by simp)
  have hOrder : (2:WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hBD (i : Fin n) : DifferentiableAt ℝ (B i) b :=
    ((hIS i).fderiv_right (m := 1) hOrder).differentiableAt one_ne_zero
  have hSym (i : Fin n) : fderiv ℝ (B i) b u w = fderiv ℝ (B i) b w u :=
    ((hIS i).isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using hOrder)).eq u w
  have hDer (y x : Y) :
      fderiv ℝ (fun b' => A b' ![y]) b x =
        ∑ i : Fin n, (g i b * fderiv ℝ (B i) b x y + B i b y * fderiv ℝ (g i) b x) := by
    let U : Fin n→Y→ℝ := fun i x' => g i x' * B i x' y
    let D : Fin n→Y→L[ℝ]ℝ := fun i =>
      g i b • ((ContinuousLinearMap.apply ℝ ℝ y).comp (fderiv ℝ (B i) b)) +
      B i b y • fderiv ℝ (g i) b
    have h (i : Fin n) : HasFDerivAt (U i) (D i) b :=
      (hgD i).hasFDerivAt.mul ((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp b (hBD i).hasFDerivAt)
    have hSum : HasFDerivAt (fun x' => ∑ i : Fin n, U i x') (∑ i : Fin n,D i) b :=
      HasFDerivAt.fun_sum (fun i _ => h i)
    have he : (fun b' => A b' ![y]) =ᶠ[𝓝 b] (fun x' => ∑ i : Fin n,U i x') := by
      filter_upwards [hV.mem_nhds hb] with x' hx'
      exact actualPhaseTranslationFromActionChart_covector_identity e A x' (hVS hx') y
    rw [he.fderiv_eq,hSum.fderiv,sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [D,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
    rfl
  have hAD := (hA.contDiffAt (hV.mem_nhds hb)).differentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  rw [actualPhaseOneForm_extDeriv_eval A b hAD u w,hDer w u,hDer u w,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = fderiv ℝ (g i) b u * B i b w - fderiv ℝ (g i) b w * B i b u
  rw [hSym i]
  ring

#print axioms actualPhaseTranslationFromActionChart_exterior_eq
end CannasHarness.Smooth.Ch18JointRegular
