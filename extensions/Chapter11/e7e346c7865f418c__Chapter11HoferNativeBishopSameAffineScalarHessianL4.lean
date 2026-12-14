import CannasHarness.Chapter11HoferNativeFourthProjectedJetL4
import CannasHarness.Chapter11HoferNativeBishopSameAffineThirdEnergy

/-! Same-chart, same-row scalar Hessian L⁴ budgets. These use the
already established true second and third energies on their genuine
windows. The one new compact cutoff is common to the original tail
and every coordinate. No fourth-order derivatives are assumed or
claimed by this bridge. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19800000
set_option synthInstance.maxHeartbeats 1180000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem NativeBishopActualSmallSignedCRWindow.same_actual_scalar_hessian_local_L4
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let K := nativeBishopActualChartCylindricalJ α X J W.chart 0
    let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    ∃ D₀ D₁ D₂ : ℝ,0≤D₀ ∧ 0≤D₁ ∧ 0≤D₂ ∧
      let H := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ F) K (B.domainRadius/2)
        D₀ C G (B.coeffOneCap*G^2)
      let S := nativeBishopCRSecondForceBudget (B.domainRadius/4) B.coeffOneCap B.coeffTwoCap G H
      let T := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ F) K D₁ C H S
      ∀ᶠ n in atTop,∀ e v : P,‖e‖≤1→(v=domainS ∨ v=domainT)→
        ∀ ℓ : F→L[ℝ]ℝ,∫ z in ball x (B.domainRadius/64),
          (ℓ (nativeBishopCRSecondJet (f n) e v z))^4 ∂ν
            ≤ (‖ℓ‖^2*((1+2*D₂^2)*H+2*T))^2 := by
  intro K C G f
  obtain ⟨D₀,D₁,hD₀,hD₁,hOld⟩ := B.same_actual_local_third_energy hη
  let r := B.domainRadius/64
  let b := B.domainRadius/32
  let s := B.domainRadius/16
  have hr : 0<r := div_pos B.domain_pos (by norm_num)
  have hrb : r<b := by dsimp [r,b]; linarith [B.domain_pos]
  have hbs : b<s := by dsimp [b,s]; linarith [B.domain_pos]
  have hsR : s<B.domainRadius := by dsimp [s]; linarith [B.domain_pos]
  have hbs₀ : b≤B.domainRadius/4 := by dsimp [b]; linarith [B.domain_pos]
  obtain ⟨χ,D₂,hCut⟩ := native_bishop_CR_interior_smooth_cut_exists x r b hr hrb
  refine ⟨D₀,D₁,D₂,hD₀,hD₁,hCut.d_nonneg,?_⟩
  intro H S T
  filter_upwards [hOld,B.same_actual_twice_linearized_rows] with n hE hSecond
  intro e v he hv ℓ
  let q := nativeBishopCRSecondJet (f n) e v
  have hQ : ContDiffOn ℝ ∞ q (ball x B.domainRadius) := (hSecond e v he).1
  obtain ⟨hI,hH,_,_,hT⟩ := hE e v he hv
  have hHsmall : nativeBishopCRLocalSquareIntegral q x b≤H :=
    (native_bishop_CR_local_square_integral_mono q x hbs₀ hI).trans hH
  have hCpt : closedBall x s⊆ball x B.domainRadius := closedBall_subset_ball hsR
  have hC (w : P) : ContinuousOn (fun z=>fderiv ℝ q z w) (closedBall x s) := by
    intro z hz
    have hDin := ((hQ z (hCpt hz)).contDiffAt (isOpen_ball.mem_nhds (hCpt hz))).continuousAt_fderiv (by simp)
    exact (hDin.clm_apply continuousAt_const).continuousWithinAt
  have hQ₁ : IntegrableOn (fun z=>‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2)
      (ball x s) ν :=
    ((((hC domainS).norm.pow 2).add ((hC domainT).norm.pow 2)).integrableOn_compact
      (isCompact_closedBall x s)).mono_set ball_subset_closedBall
  have hTs : nativeBishopCRTrueInteriorJetEnergy q x b≤T :=
    (setIntegral_mono_set hQ₁ (ae_of_all _ (fun _=>by positivity))
      (ae_of_all _ (ball_subset_ball hbs.le))).trans hT
  exact native_bishop_actual_scalar_component_L4_of_original_jet_energy q ℓ χ x r b B.domainRadius D₂ H T
    hrb (hbs.trans hsR) hCut hQ hHsmall hTs

#print axioms NativeBishopActualSmallSignedCRWindow.same_actual_scalar_hessian_local_L4
end CannasHarness.Smooth.Ch11HoferNativeBubble
