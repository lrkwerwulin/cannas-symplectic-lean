import CannasHarness.Chapter11HoferNativeBishopSameAffineInteriorHessian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ContDiff Topology Manifold
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
local notation "P" => ℝ×ℝ

theorem actual_audit_same_original_far_chart_linearized_factor_and_local_hessian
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
    let T : P := (0,1)
    let S : P := (1,0)
    let Kfun := fun n y=>fderiv ℝ (f n) y T-K (fderiv ℝ (f n) y S)
    let L := nativeBishopCRMetricLower (Module.finBasis ℝ (ℝ×E))
    let U₀ := nativeBishopCRMetricUpper (Module.finBasis ℝ (ℝ×E)) K
    let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ (ℝ×E)) K
    ∃ D : ℝ,0≤D ∧ ∀ᶠ n in atTop,
      (∀ z∈ball x B.domainRadius,
        fderiv ℝ (Kfun n) z T+K (fderiv ℝ (Kfun n) z S)=
          fderiv ℝ (fderiv ℝ (f n)) z T T+fderiv ℝ (fderiv ℝ (f n)) z S S) ∧
      ∀ e : P,‖e‖≤1→
        (∀ z∈ball x B.domainRadius,
          fderiv ℝ (fun y=>fderiv ℝ (f n) y e) z T -
            A (f n z) (fderiv ℝ (fun y=>fderiv ℝ (f n) y e) z S)=
            fderiv ℝ A (f n z) (fderiv ℝ (f n) z e) (fderiv ℝ (f n) z S) ∧
          ‖fderiv ℝ A (f n z) (fderiv ℝ (f n) z e) (fderiv ℝ (f n) z S)‖≤B.coeffOneCap*G^2) ∧
        (∫ z in ball x (B.domainRadius/4),
          (‖fderiv ℝ (fun y=>fderiv ℝ (f n) y e) z S‖^2+
            ‖fderiv ℝ (fun y=>fderiv ℝ (f n) y e) z T‖^2)
          ∂((volume : Measure ℝ).prod volume))≤
          (4*L*U₀)*((2*(B.domainRadius/2))^2*(B.coeffOneCap*G^2+(1+C)*D*G)^2) := by
  intro A K G f T S Kfun L U₀ C
  obtain ⟨D,hD,hE⟩ := B.same_actual_local_hessian_energy hη
  refine ⟨D,hD,?_⟩
  filter_upwards [B.same_actual_rows,B.same_actual_linearized_rows,hE] with n hn hLin hEn
  constructor
  · intro z hz
    have hfz : ContDiffAt ℝ ∞ (f n) z := (hn.2.2.1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)
    have h := native_bishop_actual_frozen_CR_factorization K B.center_square (f n) z hfz
    change fderiv ℝ (nativeBishopFrozenCR K (f n)) z T-
      (-K) (fderiv ℝ (nativeBishopFrozenCR K (f n)) z S)=
        fderiv ℝ (fderiv ℝ (f n)) z T T+fderiv ℝ (fderiv ℝ (f n)) z S S at h
    have hFrozen : nativeBishopFrozenCR K (f n)=Kfun n := rfl
    rw [hFrozen,neg_apply,sub_neg_eq_add] at h
    exact h
  · intro e he
    exact ⟨(hLin e he).2,hEn e he⟩

#print axioms actual_audit_same_original_far_chart_linearized_factor_and_local_hessian
