import CannasHarness.Chapter28NativeFiniteInvolutionAverage
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeFiniteInvolutionAverage

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive closing period yields the actual inverse of the
native jet as the nonnegative power A^(m-1). Minimality is irrelevant. -/
theorem nativeCyclic_inverse_power (A : E →L[ℝ] E) (m : ℕ) (hm : 0 < m)
    (hA : A ^ m = 1) :
    let B := A ^ (m-1)
    A * B = 1 ∧ B * A = 1 ∧ B ^ m = 1 := by
  have hn : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm)
  refine ⟨?_,?_,?_⟩
  · rw [← pow_succ',hn,hA]
  · rw [← pow_succ,hn,hA]
  · rw [← pow_mul, Nat.mul_comm (m-1) m,pow_mul,hA,one_pow]

theorem nativeCyclic_inverse_iterate (A B : E →L[ℝ] E) (hBA : B * A = 1) :
    ∀ j : ℕ, B ^ j * A ^ j = 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' B,pow_succ A]
    calc
      B * B^j * (A^j * A) = B * (B^j * A^j) * A := by simp only [mul_assoc]
      _ = 1 := by rw [ih,mul_one,hBA]

end Linear

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)

abbrev nativeCyclicJet (f : M → M) (p : M) : E →L[ℝ] E :=
  nativeFiniteInvolutionJet f p

theorem nativeCyclic_iterate_hasMFDerivAt (f : M → M) (hf : ContMDiff IE IE ∞ f)
    (p : M) (hp : f p = p) (j : ℕ) :
    HasMFDerivAt IE IE (f^[j]) p ((nativeCyclicJet (E:=E) f p) ^ j) := by
  let A := nativeCyclicJet (E:=E) f p
  induction j with
  | zero =>
    exact hasMFDerivAt_id (I:=IE) p
  | succ j ih =>
    have h0 : (f^[j]) p = p := Function.iterate_fixed hp j
    have hF : HasMFDerivAt IE IE f p A :=
      (hf.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
    have hF' : HasMFDerivAt IE IE f ((f^[j]) p) A :=
      (congrArg (fun q : M ↦ HasMFDerivAt IE IE f q A) h0).symm ▸ hF
    have h : HasMFDerivAt IE IE (f ∘ (f^[j])) p (A * A^j) := hF'.comp p ih
    rw [Function.iterate_succ',pow_succ']
    exact h

theorem nativeCyclicJet_period (f : M → M) (hf : ContMDiff IE IE ∞ f)
    (m : ℕ) (hfm : f^[m] = id) (p : M) (hp : f p = p) :
    (nativeCyclicJet (E:=E) f p) ^ m = 1 := by
  have hD := nativeCyclic_iterate_hasMFDerivAt f hf p hp m
  have hi : HasMFDerivAt IE IE (id : M → M) p (nativeCyclicJet (E:=E) f p ^ m) := hfm ▸ hD
  exact hi.mfderiv.symm.trans (hasMFDerivAt_id (I:=IE) p).mfderiv

/-- The actual finite cyclic average at an arbitrary native jet.
Each original iterate's centered chart is read back by the inverse power. -/
def nativeCyclicWeightedAverage (f : M → M) (m : ℕ) (p q : M) : E :=
  let A := nativeCyclicJet (E:=E) f p
  let B := A ^ (m-1)
  (m:ℝ)⁻¹ • ∑ j ∈ Finset.range m, (B^j) (nativeFiniteInvolutionCentered p ((f^[j]) q))

theorem nativeCyclicWeightedAverage_center (f : M → M) (m : ℕ) (p : M) (hp : f p = p) :
    nativeCyclicWeightedAverage (E:=E) f m p p = 0 := by
  simp only [nativeCyclicWeightedAverage,Function.iterate_fixed hp,nativeFiniteInvolutionCentered,
    sub_self,map_zero,Finset.sum_const_zero,smul_zero]

/-- True equivariance of the weighted average, at a native jet not
assumed to be identity. The end terms of the shifted sum agree by
the original iterate relation and the actual jet inverse powers. -/
theorem nativeCyclicWeightedAverage_equivariant (f : M → M) (hf : ContMDiff IE IE ∞ f)
    (m : ℕ) (hm : 0 < m) (hfm : f^[m] = id) (p : M) (hp : f p = p) (q : M) :
    nativeCyclicWeightedAverage (E:=E) f m p (f q) =
      nativeCyclicJet f p (nativeCyclicWeightedAverage f m p q) := by
  let A := nativeCyclicJet (E:=E) f p
  let B := A ^ (m-1)
  let c := nativeFiniteInvolutionCentered (E:=E) p
  have hh := nativeCyclic_inverse_power A m hm (nativeCyclicJet_period f hf m hfm p hp)
  have hAB : A * B = 1 := hh.1
  have hBm : B ^ m = 1 := hh.2.2
  let k (j : ℕ) := (B^j) (c ((f^[j]) q))
  have hk : k m = k 0 := by
    change (B^m) (c ((f^[m]) q)) = (B^0) (c ((f^[0]) q))
    rw [hBm,hfm,pow_zero,Function.iterate_zero]
  have hShift : (∑ j ∈ Finset.range m, k (j+1)) = ∑ j ∈ Finset.range m, k j := by
    apply add_right_cancel (b:=k 0)
    rw [← Finset.sum_range_succ' k m,Finset.sum_range_succ k m,hk]
  change (m:ℝ)⁻¹ • (∑ j ∈ Finset.range m, (B^j) (c ((f^[j]) (f q)))) =
    A ((m:ℝ)⁻¹ • (∑ j ∈ Finset.range m, k j))
  rw [map_smul]
  apply congrArg (fun v : E ↦ (m:ℝ)⁻¹ • v)
  calc
    (∑ j ∈ Finset.range m, (B^j) (c ((f^[j]) (f q)))) =
        ∑ j ∈ Finset.range m, A (k (j+1)) := by
      apply Finset.sum_congr rfl
      intro j _
      have hJ : A * (B^(j+1)) = B^j := by
        rw [pow_succ' B,← mul_assoc,hAB,one_mul]
      have hX := congrArg (fun L : E →L[ℝ] E ↦ L (c ((f^[j+1]) q))) hJ
      simpa only [k, mul_apply_eq_comp, Function.iterate_succ_apply] using hX.symm
    _ = A (∑ j ∈ Finset.range m, k (j+1)) := (map_sum A (fun j ↦ k (j+1)) _).symm
    _ = A (∑ j ∈ Finset.range m, k j) := congrArg A hShift

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- Literal model-coordinate average to which ordinary IFT applies. -/
def nativeCyclicWeightedModelMap (f : M → M) (m : ℕ) (p : M) : E → E :=
  nativeCyclicWeightedAverage f m p ∘ (extChartAt IE p).symm

theorem nativeCyclic_preferred_inverse_center_jet (p : M) :
    HasMFDerivAt IE IE (extChartAt IE p).symm (extChartAt IE p p)
      (ContinuousLinearMap.id ℝ E) := by
  let b := extChartAt IE p
  let y := b p
  have hy : y ∈ b.target := mem_extChartAt_target p
  have hS : ContMDiffAt IE IE ∞ b.symm y :=
    (contMDiffOn_extChartAt_symm (I:=IE) p y hy).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
  have hD := (hS.mdifferentiableAt (by simp)).hasMFDerivAt
  have hJ := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
  change (mfderivWithin IE IE b.symm (range IE) y : E →L[ℝ] E) =
    ContinuousLinearMap.id ℝ E at hJ
  rw [ModelWithCorners.range_eq_univ IE,mfderivWithin_univ] at hJ
  exact hD.congr_mfderiv hJ

/-- The actual averaged map has a smooth germ and native identity
jet in the fixed original tangent coordinates. -/
theorem nativeCyclicWeightedModelMap_center_data (f : M → M) (hf : ContMDiff IE IE ∞ f)
    (m : ℕ) (hm : 0 < m) (hfm : f^[m] = id) (p : M) (hp : f p = p) :
    ContDiffAt ℝ ∞ (nativeCyclicWeightedModelMap f m p) (extChartAt IE p p) ∧
    HasFDerivAt (nativeCyclicWeightedModelMap f m p) (ContinuousLinearMap.id ℝ E) (extChartAt IE p p) := by
  let A := nativeCyclicJet (E:=E) f p
  let B := A ^ (m-1)
  let c := nativeFiniteInvolutionCentered (E:=E) p
  let b := extChartAt IE p
  let y := b p
  let k (j : ℕ) : E → E := fun t ↦ (B^j) (c ((f^[j]) (b.symm t)))
  have hy : y ∈ b.target := mem_extChartAt_target p
  have hyP : b.symm y = p := b.left_inv (mem_extChartAt_source p)
  have hbS : ContMDiffAt IE IE ∞ b.symm y :=
    (contMDiffOn_extChartAt_symm (I:=IE) p y hy).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
  have hbD : HasMFDerivAt IE IE b.symm y (ContinuousLinearMap.id ℝ E) :=
    nativeCyclic_preferred_inverse_center_jet p
  have hC : ContMDiffAt IE IE ∞ c p := by
    have hbC : ContMDiffAt IE IE ∞ (chartAt E p : M → E) p :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=IE) p) (mem_chart_source E p)
    have hs : ContDiff ℝ ∞ (fun v : E ↦ v - chartAt E p p) :=
      contDiff_id.sub contDiff_const
    exact hs.contMDiff.contMDiffAt.comp p hbC
  have hCD : HasMFDerivAt IE IE c p (ContinuousLinearMap.id ℝ E) :=
    nativeFiniteInvolutionCentered_jet p
  have hBA := (nativeCyclic_inverse_power A m hm (nativeCyclicJet_period f hf m hfm p hp)).2.1
  have hh (j : ℕ) : (f^[j]) (b.symm y) = p :=
    (congrArg (f^[j]) hyP).trans (Function.iterate_fixed hp j)
  have hkS (j : ℕ) : ContDiffAt ℝ ∞ (k j) y := by
    have hcs : ContMDiffAt IE IE ∞ c ((f^[j]) (b.symm y)) := (hh j).symm ▸ hC
    have hgs : ContMDiffAt IE IE ∞ (c ∘ (f^[j]) ∘ b.symm) y :=
      hcs.comp y ((hf.iterate j).contMDiffAt.comp y hbS)
    exact ((B^j).contMDiff.contMDiffAt.comp y hgs).contDiffAt
  have hkD (j : ℕ) : HasFDerivAt (k j) (ContinuousLinearMap.id ℝ E) y := by
    have hd : HasMFDerivAt IE IE (f^[j]) (b.symm y) (A^j) :=
      (congrArg (fun q : M ↦ HasMFDerivAt IE IE (f^[j]) q (A^j)) hyP).symm ▸
        nativeCyclic_iterate_hasMFDerivAt f hf p hp j
    have hF : HasMFDerivAt IE IE ((f^[j]) ∘ b.symm) y (A^j) :=
      (hd.comp y hbD).congr_mfderiv (ContinuousLinearMap.comp_id _)
    have hcD : HasMFDerivAt IE IE c ((f^[j]) (b.symm y)) (ContinuousLinearMap.id ℝ E) :=
      (congrArg (fun q : M ↦ HasMFDerivAt IE IE c q (ContinuousLinearMap.id ℝ E)) (hh j)).symm ▸ hCD
    have hG : HasMFDerivAt IE IE (c ∘ (f^[j]) ∘ b.symm) y (A^j) :=
      (hcD.comp y hF).congr_mfderiv (ContinuousLinearMap.id_comp _)
    have he : (B^j).comp (A^j) = ContinuousLinearMap.id ℝ E :=
      nativeCyclic_inverse_iterate A B hBA j
    exact (((B^j).hasFDerivAt.hasMFDerivAt.comp y hG).congr_mfderiv he).hasFDerivAt
  have hμ0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hL : (m:ℝ)⁻¹ • (∑ _j ∈ Finset.range m, ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ hμ0,one_smul]
  refine ⟨(ContDiffAt.sum (s:=Finset.range m) (fun j _ ↦ hkS j)).const_smul _,?_⟩
  have h := (HasFDerivAt.fun_sum (u:=Finset.range m) (fun j _ ↦ hkD j)).const_smul (m:ℝ)⁻¹
  exact h.congr_fderiv hL

end Native

#print axioms nativeCyclic_inverse_power
#print axioms nativeCyclic_inverse_iterate
#print axioms nativeCyclic_iterate_hasMFDerivAt
#print axioms nativeCyclicJet_period
#print axioms nativeCyclicWeightedAverage_equivariant
#print axioms nativeCyclicWeightedModelMap_center_data
end CannasHarness.Chapter28NativeCyclicWeightedAverage
