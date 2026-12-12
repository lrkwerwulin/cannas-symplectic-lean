import CannasHarness.Chapter11HoferNativeCRSecondDistributionPairing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A single true nonempty neighborhood of the axis point, not a
separately chosen cutoff per test. A smooth plateau admits every
C¹ test supported in the same inner ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem actual_native_hofer_reflected_CR_local_distribution_L2_test_bound
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    ∃ a b c d ε : ℝ,0<ε∧ball p ε⊆Ioo a b×ˢIoo c d∧nativeHoferCRClosedRectangle a b c d⊆U∧
      ∀ e : P,∃ A≥0,∀ (ℓ : W→L[ℝ]ℝ),‖ℓ‖≤1→∀ w : P,(w=domainS∨w=domainT)→
        ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          ‖nativeHoferCRSecondDistributionPairing f ℓ e w φ a b c d‖≤
            A*Real.sqrt (∫ z,φ z^2 ∂nativeHoferCRRectMeasure a b c d) := by
  let f := nativeHoferEvenOddExtension v
  obtain ⟨ρ,hρ,hBall,hPair⟩ := actual_native_hofer_reflected_CR_second_distribution_pairing_L2_near_axis
    C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let s := ρ/2
  let a := p.1-s
  let b := p.1+s
  let c := p.2-s
  let d := p.2+s
  let ε := s/4
  have hs : 0<s := half_pos hρ
  have hε : 0<ε := by dsimp [ε]; positivity
  have hab : a≤b := by dsimp [a,b]; linarith
  have hcd : c≤d := by dsimp [c,d]; linarith
  have hRC : nativeHoferCRClosedRectangle a b c d=closedBall p s := by
    change Icc (p.1-s) (p.1+s)×ˢIcc (p.2-s) (p.2+s)=closedBall p s
    rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]
  have hRO : Ioo a b×ˢIoo c d=ball p s := by
    change Ioo (p.1-s) (p.1+s)×ˢIoo (p.2-s) (p.2+s)=ball p s
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hRCB : nativeHoferCRClosedRectangle a b c d⊆ball p ρ := by
    rw [hRC]
    exact closedBall_subset_ball (half_lt_self hρ)
  have hInner : ball p ε⊆Ioo a b×ˢIoo c d := by
    rw [hRO]
    exact ball_subset_ball (by dsimp [ε]; linarith)
  let ψ : ContDiffBump p := ⟨ε,s/2,hε,by dsimp [ε]; linarith⟩
  have hψ : ContDiff ℝ 1 (ψ : P→ℝ) := ψ.contDiff
  have hψS : tsupport (ψ : P→ℝ)⊆Ioo a b×ˢIoo c d := by
    rw [ψ.tsupport_eq,hRO]
    exact closedBall_subset_ball (half_lt_self hs)
  refine ⟨a,b,c,d,ε,hε,hInner,hRCB.trans hBall,?_⟩
  intro e
  obtain ⟨A,hA,hA'⟩ : NativeHoferCRBoundedSecondDistributionPairing f ψ e a b c d :=
    hPair a b c d hab hcd hRCB ψ hψ hψS e
  refine ⟨A,hA,?_⟩
  intro ℓ hℓ w hw φ hφ hφS
  exact hA' ℓ hℓ w hw φ hφ (hφS.trans hInner)
    (fun z hz=>ψ.one_of_mem_closedBall (ball_subset_closedBall (hφS hz)))
#print axioms actual_native_hofer_reflected_CR_local_distribution_L2_test_bound
end CannasHarness.Smooth.Ch11HoferNativeBoundary
