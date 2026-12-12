import CannasHarness.Chapter18ActualClosedOneFormNativePrimitive

/-! Actual closed one-form on an open chart cylinder with the
clock last. Its true mixed derivative shows that the finite
integral of its clock coefficient has the actual difference of
the two horizontal endpoint covectors as Fréchet derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Smooth.Ch18RadialPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z" => (E×ℝ)
local notation "OneZ" => (Z [⋀^Fin 1]→L[ℝ]ℝ)
local notation "clock" => ((0,1):Z)
local notation "space" => (fun u : E => ((u,0):Z))

def oneFormHomotopyClockFunction (A : Z→OneZ) (q : Z) : ℝ :=
  nativeOneFormCovector A q clock

def oneFormHomotopyHorizontalTrace (A : Z→OneZ) (t : ℝ) (y : E) : E→L[ℝ]ℝ :=
  (nativeOneFormCovector A (y,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

def oneFormHomotopyClockIntegral (A : Z→OneZ) (y : E) : ℝ :=
  ∫ t in (0:ℝ)..1, oneFormHomotopyClockFunction A (y,t)

private theorem nativeCylinderCovector_smooth
    (A : Z→OneZ) {V : Set Z} (hA : ContDiffOn ℝ ∞ A V) :
    ContDiffOn ℝ ∞ (nativeOneFormCovector A) V :=
  (nativeOneFormCovectorReadout (E:=Z)).contDiff.comp_contDiffOn hA

theorem actual_closed_one_form_mixed_clock_derivative
    (A : Z→OneZ) (y : E) (t : ℝ) (u : E)
    (hA : DifferentiableAt ℝ A (y,t)) (hC : extDeriv A (y,t)=0) :
    HasDerivAt (fun r : ℝ => oneFormHomotopyHorizontalTrace A r y u)
      (fixedIntervalSpatialDerivative (oneFormHomotopyClockFunction A) y t u) t := by
  let q : Z := (y,t)
  let C := nativeOneFormCovector A
  let L0 : (Z→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ clock
  let L1 : (Z→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (space u)
  have hD : DifferentiableAt ℝ C q :=
    (nativeOneFormCovectorReadout (E:=Z)).differentiableAt.comp q hA
  have hF : HasFDerivAt (oneFormHomotopyClockFunction A) (L0.comp (fderiv ℝ C q)) q :=
    L0.hasFDerivAt.comp q hD.hasFDerivAt
  have hJ : HasFDerivAt (fun z : E => (z,t)) (ContinuousLinearMap.inl ℝ E ℝ) y :=
    hasFDerivAt_prodMk_left y t
  let j : E→Z := fun z => (z,t)
  have hCom : HasFDerivAt ((oneFormHomotopyClockFunction A) ∘ j)
      ((L0.comp (fderiv ℝ C q)).comp (ContinuousLinearMap.inl ℝ E ℝ)) y :=
    hF.comp y hJ
  have hCom' : HasFDerivAt (fun z : E => oneFormHomotopyClockFunction A (z,t))
      ((L0.comp (fderiv ℝ C q)).comp (ContinuousLinearMap.inl ℝ E ℝ)) y := hCom
  have he := (fixedIntervalSpatialDerivative_hasFDerivAt (oneFormHomotopyClockFunction A) y t
    hF.differentiableAt).unique hCom' 
  have he' : fixedIntervalSpatialDerivative (oneFormHomotopyClockFunction A) y t u =
      fderiv ℝ C q (space u) clock := DFunLike.congr_fun he u
  have hSym := actual_closed_one_form_covector_derivative_symmetric A q hA hC (space u) clock
  have hJ' : HasDerivAt (fun r : ℝ => (y,r)) clock t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  have hd := (L1.hasFDerivAt.comp q hD.hasFDerivAt).comp_hasDerivAt t hJ'
  rw [he',hSym]
  exact hd

variable [FiniteDimensional ℝ E]

theorem actual_closed_one_form_clock_integral_endpoint
    (A : Z→OneZ) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A (W×ˢ(univ : Set ℝ)))
    (hClosed : ∀ q∈W×ˢ(univ : Set ℝ), extDeriv A q=0) :
    ContDiffOn ℝ ∞ (oneFormHomotopyClockIntegral A) W ∧
      ∀ y∈W, HasFDerivAt (oneFormHomotopyClockIntegral A)
        (oneFormHomotopyHorizontalTrace A 1 y-oneFormHomotopyHorizontalTrace A 0 y) y := by
  let V := W×ˢ(univ : Set ℝ)
  let F := oneFormHomotopyClockFunction A
  let D := fixedIntervalSpatialDerivative F
  let B := oneFormHomotopyHorizontalTrace A
  have hV : IsOpen V := hW.prod isOpen_univ
  have hC := nativeCylinderCovector_smooth A hA
  have hF : ContDiffOn ℝ ∞ F V :=
    (ContinuousLinearMap.apply ℝ ℝ clock).contDiff.comp_contDiffOn hC
  have hB (t : ℝ) : ContDiffOn ℝ ∞ (B t) W := by
    have ht : ContDiff ℝ ∞ (fun z : E => (z,t)) := contDiff_id.prodMk contDiff_const
    have hct := hC.comp ht.contDiffOn (fun z hz => (show (z,t)∈V from ⟨hz,mem_univ _⟩))
    exact hct.clm_comp contDiffOn_const
  have hK (y : E) (hy : y∈W) : HasFDerivAt (oneFormHomotopyClockIntegral A) (B 1 y-B 0 y) y := by
    obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hW y hy
    let S := Metric.closedBall y (r/2)
    have hSn : S∈𝓝 y := Metric.closedBall_mem_nhds y (half_pos hr)
    have hS : IsCompact S := isCompact_closedBall y (r/2)
    have hSU : S⊆W := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hR
    have hRect : S×ˢIcc (0:ℝ) 1 ⊆ V := fun z hz => ⟨hSU hz.1,mem_univ _⟩
    obtain ⟨hI,hK'⟩ := actual_fixed_interval_integral_differentiable F hV hF y hS hSn hRect
    have hEq : (∫ t in (0:ℝ)..1, D y t)=B 1 y-B 0 y := by
      apply ContinuousLinearMap.ext
      intro u
      rw [ContinuousLinearMap.intervalIntegral_apply hI]
      have hE : ContinuousOn (D y) (Icc (0:ℝ) 1) :=
        (fixedIntervalSpatialDerivative_continuousOn F hV hF).comp
          (continuous_const.prodMk continuous_id).continuousOn (fun t _ => (show (y,t)∈V from ⟨hy,mem_univ _⟩))
      have hEu : ContinuousOn (fun t : ℝ => D y t u) (Icc (0:ℝ) 1) :=
        (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hE
      have hDt (t : ℝ) (_ht : t∈uIcc (0:ℝ) 1) :
          HasDerivAt (fun r : ℝ => B r y u) (D y t u) t := by
        have hmem : (y,t)∈V := ⟨hy,mem_univ _⟩
        exact actual_closed_one_form_mixed_clock_derivative A y t u
          ((hA.contDiffAt (hV.mem_nhds hmem)).differentiableAt (by simp)) (hClosed _ hmem)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDt (hEu.intervalIntegrable_of_Icc zero_le_one)]
      rfl
    rw [hEq] at hK'
    exact hK'
  refine ⟨(contDiffOn_infty_iff_fderiv_of_isOpen hW).2 ⟨?_,?_⟩,hK⟩
  · intro y hy
    exact (hK y hy).differentiableAt.differentiableWithinAt
  · exact ((hB 1).sub (hB 0)).congr (fun y hy => (hK y hy).fderiv)

#print axioms actual_closed_one_form_mixed_clock_derivative
#print axioms actual_closed_one_form_clock_integral_endpoint
end CannasHarness.Smooth.Ch18RadialPrimitive
