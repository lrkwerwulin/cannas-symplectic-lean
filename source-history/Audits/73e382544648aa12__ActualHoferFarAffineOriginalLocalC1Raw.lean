import CannasHarness.Chapter11HoferNativeBishopSameFarActualLocalC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
local notation "P" => ℝ×ℝ

theorem actual_audit_original_far_affine_same_chart_local_C1_limit
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ (ℝ×E))
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let v := fun z=>W.chart ((g z).1,W.v z)
    let γ := B.domainRadius/32
    (∃ L : ℝ,0≤L ∧ ∀ᶠ n in atTop,∀ z w : P,z∈closedBall x γ→w∈closedBall x γ→
      ‖fderiv ℝ (fun y=>W.chart (a n y,u n y)) z-
        fderiv ℝ (fun y=>W.chart (a n y,u n y)) w‖≤L*Real.sqrt (dist z w)) ∧
    ∃ (φ : ℕ→ℕ) (D : P→P→L[ℝ](ℝ×E)),
      StrictMono φ ∧
      TendstoUniformlyOn (fun n z=>W.chart (a (φ n) z,u (φ n) z)) v atTop (closedBall x γ) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (fun z=>W.chart (a (φ n) z,u (φ n) z))) D atTop
        (closedBall x γ) ∧
      ContDiffOn ℝ 1 v (ball x γ) ∧
      (∀ z∈closedBall x γ,v z∈closedBall (0:ℝ×E) (B.targetRadius/2)) ∧
      ∀ z∈ball x γ,HasFDerivAt v (D z) z ∧ D z (0,1)=A (v z) (D z (1,0)) := by
  intro A v γ
  refine ⟨B.same_actual_derivative_holder hη,?_⟩
  obtain ⟨φ,D,hD,hIm,hCR⟩ := B.same_real_chart_local_C1_limit hη
  refine ⟨φ,D,hD.strict_subsequence,hD.actual_value_limit,hD.actual_operator_limit,
    hD.limit_C1,hIm,?_⟩
  intro z hz
  have hd := hD.actual_derivative z hz
  have he := hCR z hz
  rw [hd.fderiv] at he
  exact ⟨hd,he⟩

#print axioms actual_audit_original_far_affine_same_chart_local_C1_limit
