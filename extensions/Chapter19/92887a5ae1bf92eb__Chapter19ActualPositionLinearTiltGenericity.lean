import CannasHarness.Chapter19ActualPositionRegularValues
import CannasHarness.Chapter19ActualPositionMorseIsolation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! A precise generic statement on the actual finite-dimensional space
of linear perturbations of an arbitrary given potential. The good
perturbations are a dense G-delta of full additive Haar measure. This
does not introduce a topology on a space of smooth functions. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function Module MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch19PositionOnly

open Ch19ActualLegendre (Covector)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def modelToCovector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] Covector E := by
  let L : Module.Dual ℝ E ≃ₗ[ℝ] Covector E := LinearMap.toContinuousLinearMap
  exact ContinuousLinearEquiv.ofFinrankEq ((Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans L.finrank_eq)

def transportedGradient (J : E ≃L[ℝ] Covector E) (F : E → ℝ) (u : Covector E) : Covector E :=
  fderiv ℝ F (J.symm u)

omit [FiniteDimensional ℝ E] in
theorem transportedGradient_contDiffOn {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) (J : E ≃L[ℝ] Covector E) :
    ContDiffOn ℝ 1 (transportedGradient J F) (J.symm ⁻¹' U) := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by decide)
  have hJ : ContDiff ℝ 1 (J.symm : Covector E → E) := J.symm.contDiff
  exact hD.comp hJ.contDiffOn (fun _ ht => ht)

omit [FiniteDimensional ℝ E] in
theorem transportedGradient_fderiv_at {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) (J : E ≃L[ℝ] Covector E)
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (transportedGradient J F) (J x) =
      (actualHessian F x).comp (J.symm : Covector E →L[ℝ] E) := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by decide)
  have hG : HasFDerivAt (fderiv ℝ F) (actualHessian F x) (J.symm (J x)) := by
    rw [J.symm_apply_apply]
    exact (((hD x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  exact (hG.comp (J x) (J.symm : Covector E →L[ℝ] E).hasFDerivAt).fderiv

private theorem det_ne_zero_of_bijective {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {D : W →L[ℝ] W} (hD : Bijective D) :
    D.det ≠ 0 := by
  let e := LinearEquiv.ofBijective D.toLinearMap hD
  have hinv : e.symm.toLinearMap.comp D.toLinearMap = LinearMap.id := by
    ext x
    exact e.symm_apply_apply x
  have he := congrArg (fun T : W →ₗ[ℝ] W => LinearMap.det T) hinv
  rw [LinearMap.det_comp, LinearMap.det_id] at he
  intro h
  change LinearMap.det D.toLinearMap = 0 at h
  rw [h,mul_zero] at he
  exact zero_ne_one he

omit [FiniteDimensional ℝ E] in
theorem mem_criticalSet_linearTilt_iff {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U) {x : E} (hx : x ∈ U) (ℓ : Covector E) :
    x ∈ criticalSet U (linearTilt F ℓ) ↔ fderiv ℝ F x = ℓ := by
  change (x ∈ U ∧ fderiv ℝ (linearTilt F ℓ) x = 0) ↔ _
  rw [linearTilt_fderiv (((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero), sub_eq_zero]
  simp only [hx,true_and]

theorem transported_regular_iff_actual_Morse_tilt {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) (J : E ≃L[ℝ] Covector E) (ℓ : Covector E) :
    ℓ ∈ actualRegularValues (J.symm ⁻¹' U) (transportedGradient J F) ↔ MorseOn U (linearTilt F ℓ) := by
  have hF₁ : ContDiffOn ℝ 1 F U := hF.of_le (by decide)
  rw [mem_actualRegularValues]
  constructor
  · intro h x hx
    have hxU : x ∈ U := hx.1
    have he := (mem_criticalSet_linearTilt_iff hU hF₁ hxU ℓ).mp hx
    have hg : transportedGradient J F (J x) = ℓ := by simpa only [transportedGradient,J.symm_apply_apply] using he
    have hu : J x ∈ J.symm ⁻¹' U := by simpa only [mem_preimage,J.symm_apply_apply] using hxU
    have hd := h (J x) hu hg
    have hbij : Bijective (fderiv ℝ (transportedGradient J F) (J x)) :=
      ((fderiv ℝ (transportedGradient J F) (J x)).toContinuousLinearEquivOfDetNeZero hd).bijective
    rw [transportedGradient_fderiv_at hU hF J hxU] at hbij
    rw [linearTilt_hessian hU hF₁ hxU]
    exact (EquivLike.bijective_comp J.symm (actualHessian F x)).mp hbij
  · intro h y hy he
    let x := J.symm y
    have hxU : x ∈ U := hy
    have hx : x ∈ criticalSet U (linearTilt F ℓ) :=
      (mem_criticalSet_linearTilt_iff hU hF₁ hxU ℓ).mpr he
    have hb := h x hx
    rw [linearTilt_hessian hU hF₁ hxU] at hb
    have hbij : Bijective ((actualHessian F x).comp (J.symm : Covector E →L[ℝ] E)) :=
      (EquivLike.bijective_comp J.symm (actualHessian F x)).mpr hb
    have hf := transportedGradient_fderiv_at hU hF J hxU
    have hj : J x = y := J.apply_symm_apply y
    rw [hj] at hf
    rw [hf]
    exact det_ne_zero_of_bijective hbij

/-- On the actual continuous dual of the original chart, not a surrogate
space of prechosen gradient offsets. -/
theorem actual_Morse_tilt_parameters_full_dense_Gdelta
    [MeasurableSpace (Covector E)] [BorelSpace (Covector E)]
    (μ : Measure (Covector E)) [IsAddHaarMeasure μ]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    IsGδ {ℓ : Covector E | MorseOn U (linearTilt F ℓ)} ∧
      Dense {ℓ : Covector E | MorseOn U (linearTilt F ℓ)} ∧
      ∀ᵐ ℓ ∂μ, MorseOn U (linearTilt F ℓ) := by
  let J := modelToCovector E
  let R := actualRegularValues (J.symm ⁻¹' U) (transportedGradient J F)
  have hR : R = {ℓ : Covector E | MorseOn U (linearTilt F ℓ)} :=
    Set.ext (transported_regular_iff_actual_Morse_tilt hU hF J)
  have hW : IsOpen (J.symm ⁻¹' U) := hU.preimage J.symm.continuous
  have hG := transportedGradient_contDiffOn hU hF J
  have hg : IsGδ R := actualRegularValues_isGδ hW hG
  obtain ⟨ha,hd⟩ := actualRegularValues_full_and_dense μ hW hG
  change IsGδ _ ∧ Dense _ ∧ ∀ᵐ ℓ ∂μ, ℓ ∈ {ℓ : Covector E | MorseOn U (linearTilt F ℓ)}
  rw [← hR]
  exact ⟨hg,hd,ha⟩

theorem arbitrarily_small_actual_Morse_tilts {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : Covector E, ‖ℓ‖ < ε ∧ MorseOn U (linearTilt F ℓ) := by
  classical
  letI : MeasurableSpace (Covector E) := borel (Covector E)
  letI : BorelSpace (Covector E) := ⟨rfl⟩
  let b := Basis.ofVectorSpace ℝ (Covector E)
  letI : Finite (Basis.ofVectorSpaceIndex ℝ (Covector E)) := Module.Finite.finite_basis b
  letI : Fintype (Basis.ofVectorSpaceIndex ℝ (Covector E)) := Fintype.ofFinite _
  have hd := (actual_Morse_tilt_parameters_full_dense_Gdelta b.addHaar hU hF).2.1
  obtain ⟨ℓ,hm,hdist⟩ := hd.exists_dist_lt 0 hε
  exact ⟨ℓ,by simpa only [dist_comm 0 ℓ,dist_zero_right] using hdist,hm⟩

theorem ae_actual_tilt_has_only_constant_trajectories
    [MeasurableSpace (Covector E)] [BorelSpace (Covector E)]
    (μ : Measure (Covector E)) [IsAddHaarMeasure μ]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    ∀ᵐ ℓ ∂μ, IsDiscrete (criticalSet U (linearTilt F ℓ)) ∧
      ∀ {a b : ℝ}, a < b → ∀ γ : ℝ → E, ContinuousOn γ (Icc a b) →
        MapsTo γ (Icc a b) U → ActualEulerLagrangeOn (linearTilt F ℓ) γ a b →
          EqOn γ (fun _ => γ a) (Icc a b) := by
  filter_upwards [(actual_Morse_tilt_parameters_full_dense_Gdelta μ hU hF).2.2] with ℓ hm
  have ht := linearTilt_contDiffOn hF ℓ
  have hd := criticalSet_isDiscrete_of_MorseOn hU ht hm
  exact ⟨hd,fun hab _ hc hg he => actual_critical_trajectory_eq_constant hU (ht.of_le (by decide))
    hd hab hc hg he⟩

#print axioms transported_regular_iff_actual_Morse_tilt
#print axioms actual_Morse_tilt_parameters_full_dense_Gdelta
#print axioms arbitrarily_small_actual_Morse_tilts
#print axioms ae_actual_tilt_has_only_constant_trajectories

end CannasHarness.Smooth.Ch19PositionOnly
