import CannasHarness.Chapter11HoferNativeBishopSameAffineScalarHessianL4

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19700000
set_option synthInstance.maxHeartbeats 1190000
noncomputable section
open Set Filter Metric Function Manifold Topology MeasureTheory
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
local notation "P" => ℝ×ℝ

theorem actual_audit_far_affine_same_original_scalar_Hessian_L4
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ (ℝ×E))
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let K := nativeBishopActualChartCylindricalJ α X J W.chart 0
    let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ (ℝ×E)) K
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    ∃ D₀ D₁ D₂ : ℝ,0≤D₀ ∧ 0≤D₁ ∧ 0≤D₂ ∧
      let H := nativeBishopCRInteriorCutoffCap (Module.finBasis ℝ (ℝ×E)) K (B.domainRadius/2)
        D₀ C G (B.coeffOneCap*G^2)
      let S := nativeBishopCRSecondForceBudget (B.domainRadius/4) B.coeffOneCap B.coeffTwoCap G H
      let T := nativeBishopCRHigherCutoffBudget (Module.finBasis ℝ (ℝ×E)) K D₁ C H S
      ∀ᶠ n in atTop,∀ e v : P,‖e‖≤1→(v=(1,0) ∨ v=(0,1))→
        ∀ ℓ : (ℝ×E)→L[ℝ]ℝ,
          (∫ z in ball x (B.domainRadius/64),
            (ℓ (fderiv ℝ (fun y=>fderiv ℝ (f n) y e) z v))^4 ∂((volume : Measure ℝ).prod volume))
            ≤ (‖ℓ‖^2*((1+2*D₂^2)*H+2*T))^2 :=
  B.same_actual_scalar_hessian_local_L4 hη

#print axioms actual_audit_far_affine_same_original_scalar_Hessian_L4
