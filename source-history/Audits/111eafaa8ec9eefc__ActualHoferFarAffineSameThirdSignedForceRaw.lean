import CannasHarness.Chapter11HoferNativeBishopActualThirdLinearizedRows

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1190000
set_option synthInstance.maxSize 768
noncomputable section
open Set Filter Metric Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
local notation "P" => ℝ×ℝ

theorem actual_audit_third_signed_source_literal_fourteen_term_expansion
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F→F→L[ℝ]F) (f : P→F) (e v w z : P) :
    let s : P := (1,0)
    let D₁ := fderiv ℝ A (f z)
    let D₂ := fderiv ℝ (fderiv ℝ A) (f z)
    let D₃ := fderiv ℝ (fderiv ℝ (fderiv ℝ A)) (f z)
    let q := fun e=>fderiv ℝ f z e
    let h := fun e v=>fderiv ℝ (fun y=>fderiv ℝ f y e) z v
    let k := fun e v w=>fderiv ℝ (fun y=>fderiv ℝ (fun x=>fderiv ℝ f x e) y v) z w
    nativeBishopCRThriceLinearizedForce A f e v w z=
      D₁ (q w) (k e v s)+
        ((D₂ (q w) (q v) (h e s)+D₁ (h v w) (h e s)+D₁ (q v) (k e s w))+
        (D₃ (q w) (q v) (q e) (q s)+D₂ (h v w) (q e) (q s)+
          D₂ (q v) (h e w) (q s)+D₂ (q v) (q e) (h s w))+
        (D₂ (q w) (h e v) (q s)+D₁ (k e v w) (q s)+D₁ (h e v) (h s w))+
        (D₂ (q w) (q e) (h s v)+D₁ (h e w) (h s v)+D₁ (q e) (k s v w))) := rfl

theorem actual_audit_far_affine_same_original_signed_third_equation
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let f := fun n y=>W.chart (a n y,u n y)
    let T := fun n e v w y=>fderiv ℝ (fun q=>fderiv ℝ (fun h=>fderiv ℝ (f n) h e) q v) y w
    ∀ᶠ n in atTop,∀ e v w : P,‖e‖≤1→∀ z∈ball x B.domainRadius,
      fderiv ℝ (T n e v w) z (0,1)-A (f n z) (fderiv ℝ (T n e v w) z (1,0))=
        nativeBishopCRThriceLinearizedForce A (f n) e v w z := by
  intro A f T
  filter_upwards [B.same_actual_thrice_linearized_rows] with n hn
  intro e v w he z hz
  exact (hn e v w he).2 z hz

#print axioms actual_audit_third_signed_source_literal_fourteen_term_expansion
#print axioms actual_audit_far_affine_same_original_signed_third_equation
