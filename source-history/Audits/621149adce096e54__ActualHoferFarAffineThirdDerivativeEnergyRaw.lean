import CannasHarness.Chapter11HoferNativeBishopSameAffineThirdEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ContDiff Topology Manifold
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
local notation "P" => ℝ×ℝ
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_audit_same_far_affine_second_signed_source_and_third_l2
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
    let K := A 0
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    let S : P := (1,0)
    let T : P := (0,1)
    let R := B.domainRadius
    let M₁ := B.coeffOneCap
    let M₂ := B.coeffTwoCap
    let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ (ℝ×E)) K
    let L := nativeBishopCRMetricLower (Module.finBasis ℝ (ℝ×E))
    let U₀ := nativeBishopCRMetricUpper (Module.finBasis ℝ (ℝ×E)) K
    let p := fun n e z=>fderiv ℝ (f n) z e
    let h := fun n e v z=>fderiv ℝ (p n e) z v
    let F₂ := fun n e v z=>
      fderiv ℝ A (f n z) (p n v z) (h n e S z)+
      iteratedFDeriv ℝ 2 A (f n z) ![p n v z,p n e z] (p n S z)+
      fderiv ℝ A (f n z) (h n e v z) (p n S z)+
      fderiv ℝ A (f n z) (p n e z) (h n S v z)
    ∃ D₀ D₁ : ℝ,0≤D₀ ∧ 0≤D₁ ∧
      let H := (4*L*U₀)*((2*(R/2))^2*(M₁*G^2+(1+C)*D₀*G)^2)
      let F := 4*((M₁*G)^2*(3*H)+(2*(R/4))^2*(M₂*G^3)^2)
      ∀ᶠ n in atTop,∀ e v : P,‖e‖≤1→(v=S ∨ v=T)→
        (∀ z∈ball x R,fderiv ℝ (h n e v) z T-
          A (f n z) (fderiv ℝ (h n e v) z S)=F₂ n e v z) ∧
        (Integrable (fun z=>‖F₂ n e v z‖^2) ((ν).restrict (ball x (R/4)))) ∧
        (∫ z in ball x (R/4),‖F₂ n e v z‖^2 ∂ν)≤F ∧
        (∫ z in ball x (R/16),(‖fderiv ℝ (h n e v) z S‖^2+‖fderiv ℝ (h n e v) z T‖^2) ∂ν)≤
          (8*L*U₀)*(F+((1+C)*D₁)^2*H) := by
  intro A K G f S T R M₁ M₂ C L U₀ p h F₂
  obtain ⟨D₀,D₁,h₀,h₁,hEnergy⟩ := B.same_actual_local_third_energy hη
  refine ⟨D₀,D₁,h₀,h₁,?_⟩
  intro H F
  filter_upwards [B.same_actual_twice_linearized_rows,hEnergy] with n hRow hE
  intro e v he hv
  obtain ⟨_,_,hFi,hF,hT⟩ := hE e v he hv
  exact ⟨(hRow e v he).2,hFi,hF,hT⟩

#print axioms actual_audit_same_far_affine_second_signed_source_and_third_l2
