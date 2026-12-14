import CannasHarness.Chapter23ActualCircleSameCoordinateCharts
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The exact same transverse chart of Cannas §23.1 b007:
the actual local section of the original quotient and the smooth
covector-valued pullback from the true ambient form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleLocalReducedSmooth
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta
  Ch23CircleSameCoordinateCharts Ch23CircleFourCoordinateReduction

/-- Literal `dη₁∧dη₂` in the actual two real transverse coordinates. -/
def modelArea : Two 2 :=
  (Matrix.detRowAlternating : Eta [⋀^Fin 2]→ₗ[ℝ] ℝ).mkContinuous 2 (by
    intro v
    change ‖Matrix.det v‖ ≤ 2 * ∏ i : Fin 2, ‖v i‖
    rw [Matrix.det_fin_two, Real.norm_eq_abs, Fin.prod_univ_two]
    have h₀₀ : |v 0 0| ≤ ‖v 0‖ := norm_le_pi_norm (v 0) 0
    have h₀₁ : |v 0 1| ≤ ‖v 0‖ := norm_le_pi_norm (v 0) 1
    have h₁₀ : |v 1 0| ≤ ‖v 1‖ := norm_le_pi_norm (v 1) 0
    have h₁₁ : |v 1 1| ≤ ‖v 1‖ := norm_le_pi_norm (v 1) 1
    calc
      _ ≤ |v 0 0 * v 1 1| + |v 0 1 * v 1 0| := abs_sub _ _
      _ = |v 0 0| * |v 1 1| + |v 0 1| * |v 1 0| := by rw [abs_mul,abs_mul]
      _ ≤ ‖v 0‖ * ‖v 1‖ + ‖v 0‖ * ‖v 1‖ :=
        add_le_add (mul_le_mul h₀₀ h₁₁ (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul h₀₁ h₁₀ (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring)

theorem modelArea_apply (u v : Eta) : modelArea ![u,v] = u 0 * v 1 - u 1 * v 0 :=
  Matrix.det_fin_two ![u,v]

private theorem area_pos : modelArea ![axis 0,axis 1] = 1 := by
  rw [modelArea_apply]
  simp [axis]

private theorem area_neg : modelArea ![axis 1,axis 0] = -1 := by
  rw [modelArea_apply]
  simp [axis]

private theorem reverse_basis_two (af : Two 2) : af ![axis 1,axis 0] = -af ![axis 0,axis 1] := by
  have he : (![axis 0,axis 1] : Fin 2 → Eta) ∘ Equiv.swap 0 1 = ![axis 1,axis 0] := by
    funext j
    fin_cases j <;> rfl
  have hh := af.toAlternatingMap.map_swap (v := ![axis 0,axis 1]) Fin.zero_ne_one
  exact he ▸ hh

/-- A genuine two-form on the two-dimensional real chart is exactly
its oriented basis coefficient times the fixed continuous area form. -/
theorem two_form_is_coefficient_smul (af : Two 2) : af = (af ![axis 0,axis 1]) • modelArea := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℝ (Fin 2)).ext_alternating
  intro f hf
  have e (i : Fin 2) : Pi.basisFun ℝ (Fin 2) i = axis i := by
    funext j
    simp [Pi.basisFun_apply, Pi.single_apply, axis]
  have hform : f = ![f 0,f 1] := by
    funext j
    fin_cases j <;> rfl
  have hc (i j : Fin 2) (hn : i ≠ j) : (![i,j] : Fin 2 → Fin 2) = ![0,1] ∨ ![i,j] = ![1,0] := by
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hn rfl).elim
  have hn : f 0 ≠ f 1 := fun h ↦ Fin.zero_ne_one (hf h)
  by_cases hv : f = ![0,1]
  · have he : (fun j ↦ Pi.basisFun ℝ (Fin 2) (f j)) = ![axis 0,axis 1] := by
      rw [hv]
      funext j
      fin_cases j <;> exact e _
    simp only [he,ContinuousAlternatingMap.coe_toAlternatingMap,
      ContinuousAlternatingMap.smul_apply,area_pos,smul_eq_mul,mul_one]
  · have hh : f = ![1,0] := (hc (f 0) (f 1) hn).resolve_left (fun he ↦ hv (hform.trans he)) |> hform.trans
    have he : (fun j ↦ Pi.basisFun ℝ (Fin 2) (f j)) = ![axis 1,axis 0] := by
      rw [hh]
      funext j
      fin_cases j <;> exact e _
    simp only [he,ContinuousAlternatingMap.coe_toAlternatingMap,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_neg,area_pos,mul_one,reverse_basis_two]

private def evEmpty : (Amb [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Amb) ℝ (0 : Fin 0 → Amb)).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

/-- Smooth simultaneous evaluation of a varying native continuous
alternating two-form on two varying tangent vectors. -/
private theorem smooth_evaluation_at {af : Eta → Two 4} {u v : Eta → Amb} {z : Eta}
    (hw : ContDiffAt ℝ ∞ af z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y ↦ af y ![u y,v y]) z := by
  let C₂ : Two 4 →L[ℝ] (Amb →L[ℝ] (Amb [⋀^Fin 1]→L[ℝ] ℝ)) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let C₁ : (Amb [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (Amb →L[ℝ] (Amb [⋀^Fin 0]→L[ℝ] ℝ)) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  have h₂ : ContDiff ℝ ∞ (C₂ : Two 4 → (Amb →L[ℝ] (Amb [⋀^Fin 1]→L[ℝ] ℝ))) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Two 4)
      (F := Amb →L[ℝ] (Amb [⋀^Fin 1]→L[ℝ] ℝ)) (n := ∞) C₂
  have h₁ : ContDiff ℝ ∞ (C₁ : (Amb [⋀^Fin 1]→L[ℝ] ℝ) →
      (Amb →L[ℝ] (Amb [⋀^Fin 0]→L[ℝ] ℝ))) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Amb [⋀^Fin 1]→L[ℝ] ℝ)
      (F := Amb →L[ℝ] (Amb [⋀^Fin 0]→L[ℝ] ℝ)) (n := ∞) C₁
  have hC₂ : ContDiffAt ℝ ∞ ((C₂ : Two 4 → _) ∘ af) z := h₂.contDiffAt.comp z hw
  have hf : ContDiffAt ℝ ∞ (fun y ↦ C₂ (af y) (u y)) z := hC₂.clm_apply hu
  have hC₁ : ContDiffAt ℝ ∞ (fun y ↦ C₁ (C₂ (af y) (u y))) z :=
    (show ContDiffAt ℝ ∞ ((C₁ : (Amb [⋀^Fin 1]→L[ℝ] ℝ) → _) ∘
      (fun y ↦ C₂ (af y) (u y))) z from h₁.contDiffAt.comp z hf)
  have hg : ContDiffAt ℝ ∞ (fun y ↦ C₁ (C₂ (af y) (u y)) (v y)) z := hC₁.clm_apply hv
  have hE : ContDiff ℝ ∞ (evEmpty : (Amb [⋀^Fin 0]→L[ℝ] ℝ) → ℝ) :=
    ContinuousLinearMap.contDiff evEmpty
  have he : ContDiffAt ℝ ∞ ((evEmpty : (Amb [⋀^Fin 0]→L[ℝ] ℝ) → ℝ) ∘
      (fun y ↦ C₁ (C₂ (af y) (u y)) (v y))) z := hE.contDiffAt.comp z hg
  change ContDiffAt ℝ ∞ (fun y ↦ af y (Fin.cons (u y) (Fin.cons (v y) 0))) z at he
  have ht : (fun y ↦ af y (Fin.cons (u y) (Fin.cons (v y) 0))) =
      fun y ↦ af y ![u y,v y] := by
    funext y
    apply congrArg (af y)
    funext i
    fin_cases i <;> rfl
  exact ht ▸ he

variable (μ : Amb → ℝ) (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u p : Amb)
  (hp : μ p = 0) (h : AdaptedLocalResult flow s μ u p)

/-- Time and moment are both literally zero on this original chart
section; only the transverse two coordinates move. -/
def sectionEmbed : Eta →L[ℝ] Params :=
  (0 : Eta →L[ℝ] ℝ).prod ((0 : Eta →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Eta))

def ambientSection (y : Eta) : Amb := h.c.symm (sectionEmbed y)

def levelSection (y : Eta) : ZeroFiber μ :=
  (zeroChart μ flow s u p hp h).symm (levelReindex.symm (0,y))

theorem ambientSection_center : ambientSection μ flow s u p h 0 = p := by
  change h.c.symm (sectionEmbed 0) = p
  rw [map_zero,← h.center,h.c.left_inv h.mem_center]

theorem ambientSection_smooth : ContDiffAt ℝ ∞ (ambientSection μ flow s u p h) 0 := by
  have hh : ContDiffAt ℝ ∞ h.c.symm (sectionEmbed 0) := by simpa only [map_zero] using h.smooth_inverse_here
  exact hh.comp 0 sectionEmbed.contDiff.contDiffAt

theorem levelSection_center : levelSection μ flow s u p hp h 0 = ⟨p,hp⟩ := by
  let b := zeroChart μ flow s u p hp h
  have he : b ⟨p,hp⟩ = 0 := zeroChart_center μ flow s u p hp h
  change b.symm (levelReindex.symm (0,0)) = _
  have h0 : levelReindex.symm (0,0) = 0 := map_zero _
  rw [h0,← he,b.left_inv (zeroChart_center_mem μ flow s u p hp h)]

private theorem levelSection_tendsto :
    Tendsto (levelSection μ flow s u p hp h) (𝓝 0) (𝓝 (⟨p,hp⟩ : ZeroFiber μ)) := by
  let b := zeroChart μ flow s u p hp h
  have b0 : 0 ∈ b.target := (zeroChart_center μ flow s u p hp h) ▸
    b.map_source (zeroChart_center_mem μ flow s u p hp h)
  have hB : ContinuousAt b.symm 0 := b.symm.continuousAt b0
  have hz : levelReindex.symm (0, (0 : Eta)) = 0 := map_zero _
  have ht : ContinuousAt (fun y : Eta ↦ levelReindex.symm (0,y)) 0 :=
    levelReindex.symm.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hS : ContinuousAt (levelSection μ flow s u p hp h) 0 :=
    ContinuousAt.comp_of_eq (f := fun y : Eta ↦ levelReindex.symm (0,y))
      (g := (b.symm : V 3 → ZeroFiber μ)) hB ht hz
  exact (levelSection_center μ flow s u p hp h) ▸ hS

theorem levelSection_actual_ambient :
    (fun y : Eta ↦ (levelSection μ flow s u p hp h y).val) =ᶠ[𝓝 0] ambientSection μ flow s u p h := by
  let b := zeroChart μ flow s u p hp h
  have ht0 : 0 ∈ h.c.target := h.center ▸ h.c.map_source h.mem_center
  have hE := sectionEmbed.continuous.continuousAt.preimage_mem_nhds
    (h.c.open_target.mem_nhds (show sectionEmbed 0 ∈ h.c.target by simpa using ht0))
  filter_upwards [hE] with y hy
  have hyb : levelReindex.symm (0,y) ∈ b.target := by
    change zeroEmbed (levelReindex (levelReindex.symm (0,y))) ∈ h.c.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hy
  have hh := zeroChart_inclusion μ flow s u p hp h (b.map_target hyb)
  change ambientInverseRaw μ flow s u p h (includeZero (b (b.symm (levelReindex.symm (0,y))))) =
    (levelSection μ flow s u p hp h y).val at hh
  rw [b.right_inv hyb,ambient_raw_apply,reindex_zero_inclusion,ContinuousLinearEquiv.apply_symm_apply] at hh
  exact hh.symm

variable {G : Type} [Group G] [MulAction G (ZeroFiber μ)]

/-- The same actual zero chart gives a local section of the same
original orbit projection, expressed in the given true quotient chart. -/
theorem levelSection_actual_right_inverse
    (γ : ℝ → G) (s₀ : Eta → ZeroFiber μ)
    (κ : OpenPartialHomeomorph (ActualQuotient (G := G) μ) Eta)
    (hκs : ∀ᶠ y : Eta in 𝓝 0, q (G := G) μ (s₀ y) ∈ κ.source ∧ κ (q (G := G) μ (s₀ y)) = y)
    (hAct : (fun z : ℝ × Eta ↦ ((γ z.1 • s₀ z.2 : ZeroFiber μ)).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2)) :
    ∀ᶠ y : Eta in 𝓝 0, q (G := G) μ (levelSection μ flow s u p hp h y) ∈ κ.source ∧
      κ (q (G := G) μ (levelSection μ flow s u p hp h y)) = y := by
  have hr := actual_eta_is_original_quotient_coordinate μ flow s u p hp h γ s₀ κ hκs hAct
  have hv := levelSection_tendsto μ flow s u p hp h
  have ht0 : 0 ∈ h.c.target := h.center ▸ h.c.map_source h.mem_center
  have hE := sectionEmbed.continuous.continuousAt.preimage_mem_nhds
    (h.c.open_target.mem_nhds (show sectionEmbed 0 ∈ h.c.target by simpa using ht0))
  filter_upwards [hv.eventually hr,hE,levelSection_actual_ambient μ flow s u p hp h] with y hy hmem he
  refine ⟨hy.1, hy.2.symm.trans ?_⟩
  rw [he]
  change (h.c (h.c.symm (sectionEmbed y))).2.2 = y
  rw [h.c.right_inv hmem]
  rfl

/-- The actual ambient two-form, evaluated along the actual section
with both covectors pulled back via its genuine derivative. -/
def localTransverseForm (w : Amb → Two 4) (y : Eta) : Two 2 :=
  (w (ambientSection μ flow s u p h y)).compContinuousLinearMap
    (fderiv ℝ (ambientSection μ flow s u p h) y)

def localD (w : Amb → Two 4) (y : Eta) : ℝ :=
  localTransverseForm μ flow s u p h w y ![axis 0,axis 1]

theorem localD_smooth (w : Amb → Two 4) (hw : ContDiffAt ℝ ∞ w p) :
    ContDiffAt ℝ ∞ (localD μ flow s u p h w) 0 := by
  let σ := ambientSection μ flow s u p h
  have hσ := ambientSection_smooth μ flow s u p h
  have hn : σ 0 = p := ambientSection_center μ flow s u p h
  have hwσ : ContDiffAt ℝ ∞ (w ∘ σ) 0 := (hn.symm ▸ hw).comp 0 hσ
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ σ) 0 := hσ.fderiv_right (by simp)
  have h₁ : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ σ y (axis 0)) 0 :=
    hd.clm_apply contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ σ y (axis 1)) 0 :=
    hd.clm_apply contDiffAt_const
  have he := smooth_evaluation_at hwσ h₁ h₂
  change ContDiffAt ℝ ∞ (fun y ↦ w (σ y) ![fderiv ℝ σ y (axis 0), fderiv ℝ σ y (axis 1)]) 0 at he
  have hdEq : localD μ flow s u p h w =
      (fun y ↦ w (σ y) ![fderiv ℝ σ y (axis 0), fderiv ℝ σ y (axis 1)]) := by
    funext y
    apply congrArg (w (σ y))
    funext j
    fin_cases j <;> rfl
  exact hdEq.symm ▸ he

/-- In the actual transverse chart this is a smooth germ with
values in continuous alternating two-forms, not merely separately
smooth coefficients on fixed tangent inputs. -/
theorem localTransverseForm_smooth (w : Amb → Two 4) (hw : ContDiffAt ℝ ∞ w p) :
    ContDiffAt ℝ ∞ (localTransverseForm μ flow s u p h w) 0 := by
  have hd := localD_smooth μ flow s u p h w hw
  have hh : ContDiffAt ℝ ∞ (fun y ↦ localD μ flow s u p h w y • modelArea) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight modelArea).contDiff.contDiffAt.comp 0 hd
  exact (funext fun y ↦ two_form_is_coefficient_smul (localTransverseForm μ flow s u p h w y)).symm ▸ hh

theorem localTransverseForm_literal_D (w : Amb → Two 4) (y a b : Eta) :
    localTransverseForm μ flow s u p h w y ![a,b] =
      localD μ flow s u p h w y * (a 0 * b 1 - a 1 * b 0) := by
  have he := two_form_is_coefficient_smul (localTransverseForm μ flow s u p h w y)
  exact (congrArg (fun f : Two 2 ↦ f ![a,b]) he).trans
    (congrArg (fun q ↦ localD μ flow s u p h w y * q) (modelArea_apply a b))

/-- The smooth varying chart tensor restricts at the center to the
earlier actual ambient-coordinate reduction of the same tensor,
rather than assigning an unrelated smooth family. -/
theorem localTransverseForm_matches_center_coordinate_tensor (w : Amb → Two 4) :
    localTransverseForm μ flow s u p h w 0 =
      reducedAt ((w p).compContinuousLinearMap
        (fderiv ℝ (ambientInverseRaw μ flow s u p h) 0)) := by
  let σ := ambientSection μ flow s u p h
  let A := ambientInverseRaw μ flow s u p h
  have hEmbed (y : Eta) : ambientReindex (includeEta y) = sectionEmbed y := by
    exact Prod.ext rfl (Prod.ext rfl (funext (by intro j; fin_cases j <;> rfl)))
  have hσ : σ = (A : V 4 → Amb) ∘ (includeEta : Eta → V 4) := by
    funext y
    change h.c.symm (sectionEmbed y) = A (includeEta y)
    rw [ambient_raw_apply,hEmbed]
  have hA : DifferentiableAt ℝ (A : V 4 → Amb) 0 := by
    have hh : DifferentiableAt ℝ h.c.symm (ambientReindex 0) := by
      simpa only [map_zero] using h.smooth_inverse_here.differentiableAt (by simp)
    exact hh.comp (0 : V 4) ambientReindex.differentiableAt
  have hA' : DifferentiableAt ℝ (A : V 4 → Amb) (includeEta (0 : Eta)) := by
    simpa only [map_zero] using hA
  have hdf : fderiv ℝ σ 0 = (fderiv ℝ (A : V 4 → Amb) 0).comp includeEta := by
    rw [hσ]
    simpa only [map_zero, ContinuousLinearMap.fderiv] using
      (fderiv_comp (0 : Eta) hA' includeEta.differentiableAt)
  have hp' : σ 0 = p := ambientSection_center μ flow s u p h
  change (w (σ 0)).compContinuousLinearMap (fderiv ℝ σ 0) = _
  rw [hp',hdf]
  rfl

#print axioms levelSection_actual_right_inverse
#print axioms localD_smooth
#print axioms localTransverseForm_smooth
#print axioms localTransverseForm_literal_D
#print axioms localTransverseForm_matches_center_coordinate_tensor
end CannasHarness.Ch23CircleLocalReducedSmooth
