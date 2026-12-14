import CannasHarness.Chapter11HoferNativeBishopObservedRegularWindowTopological
import CannasHarness.Chapter11HoferNativeCompactAdaptedInverse

/-! One compact target coordinate buffer gives a uniform derivative
inverse-on-image for the actual smooth embedded observation through a
native target chart. The only prelimit speed used is the given
observation-space derivative, related by the true chain rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod IR IE
local notation "IO" => ModelWithCorners.prod IR IV
local notation "IVP" => 𝓘(ℝ,ℝ×V)

private theorem native_bishop_chart_observation_has_injective_derivative
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IW IC ∞ Q Q.source) (hInv : ContMDiffOn IC IW ∞ Q.symm Q.target) :
    let B : ℝ×M→ℝ×V := Prod.map id j
    ContDiffOn ℝ ∞ (B∘Q) Q.source ∧ ∀ w∈Q.source,Injective (fderiv ℝ (B∘Q) w) := by
  let B : ℝ×M→ℝ×V := Prod.map id j
  have hBp : ContMDiff IC IO ∞ B := contMDiff_id.prodMap hj
  have hB : ContMDiff IC IVP ∞ B := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hBp
    exact hBp
  refine ⟨(hB.comp_contMDiffOn hQ).contDiffOn,?_⟩
  intro w hw
  have hy : Q w∈Q.target := Q.map_source hw
  have hF := ((hQ w hw).contMDiffAt (Q.open_source.mem_nhds hw)).mdifferentiableAt (by simp)
  have hI := ((hInv (Q w) hy).contMDiffAt (Q.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hEq : ((Q.symm : ℝ×M→W)∘(Q:W→ℝ×M))=ᶠ[𝓝 w] id :=
    Filter.eventuallyEq_of_mem (Q.open_source.mem_nhds hw) (fun _ hz=>Q.left_inv hz)
  have hLeft : (mfderiv IC IW Q.symm (Q w)).comp (mfderiv IW IC Q w)=ContinuousLinearMap.id ℝ W :=
    (mfderiv_comp w hI hF).symm.trans ((hEq.mfderiv_eq (I:=IW) (I':=IW)).trans mfderiv_id)
  have hQinject : Injective (mfderiv IW IC Q w) :=
    (show LeftInverse (mfderiv IC IW Q.symm (Q w)) (mfderiv IW IC Q w) from
      fun v=>DFunLike.congr_fun hLeft v).injective
  have hBProd : mfderiv IC IO B (Q w)=
      (ContinuousLinearMap.id ℝ (TangentSpace IR (Q w).1)).prodMap (mfderiv IE IV j (Q w).2) := by
    change mfderiv IC IO (Prod.map (id : ℝ→ℝ) j) (Q w)=_
    have hi : MDifferentiableAt IR IR id (Q w).1 := mdifferentiableAt_id
    have hjd : MDifferentiableAt IE IV j (Q w).2 := hj.mdifferentiableAt (by simp)
    rw [mfderiv_prodMap hi hjd,mfderiv_id]
  have hBpInj : Injective (mfderiv IC IO B (Q w)) := by
    rw [hBProd]
    intro x y h
    have hx := congrArg (fun v : ℝ×V=>v.1) h
    have hy := congrArg (fun v : ℝ×V=>v.2) h
    exact Prod.ext (show x.1=y.1 from hx) (hInj (Q w).2
      (show mfderiv IE IV j (Q w).2 x.2=mfderiv IE IV j (Q w).2 y.2 from hy))
  rw [←mfderiv_eq_fderiv,mfderiv_comp w (hB.mdifferentiableAt (by simp)) hF]
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hBpInj
  exact hBpInj.comp hQinject

theorem actual_native_bishop_compact_chart_coordinate_cap_from_observation
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : ∀ x,Injective (mfderiv IE IV j x))
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IW IC ∞ Q Q.source) (hInv : ContMDiffOn IC IW ∞ Q.symm Q.target)
    {K : Set W} (hK : IsCompact K) (hKS : K⊆Q.source) :
    ∃ C>0,∀ (y : P→ℝ×M) (z : P),MDifferentiableAt IP IC y z→
      y z∈Q.target→Q.symm (y z)∈K→
      let B : ℝ×M→ℝ×V := Prod.map id j
      DifferentiableAt ℝ (Q.symm∘y) z ∧
        ‖fderiv ℝ (Q.symm∘y) z‖≤C*‖fderiv ℝ (B∘y) z‖ := by
  let B : ℝ×M→ℝ×V := Prod.map id j
  let H := B∘Q
  obtain ⟨hH,hInjH⟩ := native_bishop_chart_observation_has_injective_derivative j hj hInj Q hQ hInv
  have hD : ContinuousOn (fderiv ℝ H) Q.source :=
    (hH.of_le (show (1:ℕ∞ω)≤∞ by simp)).continuousOn_fderiv_of_isOpen Q.open_source (by rfl)
  obtain ⟨c,hc,hLow⟩ := native_compact_continuous_injective_family_coercive hK
    (fderiv ℝ H) (hD.mono hKS) (fun w hw=>hInjH w (hKS hw))
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro y z hy hY hW
  let f := (Q.symm∘y : P→W)
  have hInvD := ((hInv (y z) hY).contMDiffAt (Q.open_target.mem_nhds hY)).mdifferentiableAt (by simp)
  have hf : DifferentiableAt ℝ f z := (hInvD.comp z hy).differentiableAt
  have hEq : (H∘f)=ᶠ[𝓝 z] (B∘y) := Filter.eventuallyEq_of_mem
    (hy.continuousAt.preimage_mem_nhds (Q.open_target.mem_nhds hY))
    (fun w hw=>congrArg B (Q.right_inv hw))
  have hDH : DifferentiableAt ℝ H (f z) :=
    ((hH (f z) (hKS hW)).contDiffAt (Q.open_source.mem_nhds (hKS hW))).differentiableAt (by simp)
  have hd : fderiv ℝ (B∘y) z=(fderiv ℝ H (f z)).comp (fderiv ℝ f z) :=
    ((hDH.hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq hEq.symm).fderiv
  refine ⟨hf,ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v=>?_ )⟩
  have hin := hLow (f z) hW ((fderiv ℝ f z) v)
  rw [show fderiv ℝ H (f z) (fderiv ℝ f z v)=fderiv ℝ (B∘y) z v from (DFunLike.congr_fun hd v).symm] at hin
  have hi := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hin)
  rw [div_eq_mul_inv,mul_comm] at hi
  calc
    ‖fderiv ℝ f z v‖≤c⁻¹*‖fderiv ℝ (B∘y) z v‖ := hi
    _≤c⁻¹*(‖fderiv ℝ (B∘y) z‖*‖v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ (B∘y) z).le_opNorm v) (inv_pos.mpr hc).le
    _=(c⁻¹*‖fderiv ℝ (B∘y) z‖)*‖v‖ := (mul_assoc _ _ _).symm

#print axioms actual_native_bishop_compact_chart_coordinate_cap_from_observation
end CannasHarness.Smooth.Ch11HoferNativeBubble
