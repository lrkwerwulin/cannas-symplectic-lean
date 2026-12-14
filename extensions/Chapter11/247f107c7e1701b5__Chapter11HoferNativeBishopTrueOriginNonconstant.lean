import CannasHarness.Chapter11HoferNativeBishopOriginObservationOperatorLimit

/-! On the same real origin chart, the normalized observed jet
survives and witnesses nonconstancy of the genuine local limit.
No new row selection beyond the verified C¹ refinement is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "G" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

structure NativeBishopOriginalOriginNonconstant
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→G}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g (0:P)}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) (φ : ℕ→ℕ) (D : P→P→L[ℝ]F) : Prop where
  local_actual_C1 : NativeBishopActualInteriorChartC1 0 (B.domainRadius/32)
    (fun n z=>W.chart (a n z,u n z)) (fun z=>W.chart ((g z).1,W.v z)) φ D
  limit_signed :
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    ∀ z∈ball 0 (B.domainRadius/32),fderiv ℝ f₀ z domainT=A (f₀ z) (fderiv ℝ f₀ z domainS)
  observer_center_derivative :
    HasFDerivAt g ((fderiv ℝ (nativeBishopTrueChartObservation j W.chart) (0:F)).comp (D 0)) (0:P)
  observer_center_derivatives_tendsto :
    Tendsto (fun n=>fderiv ℝ (fun z=>(a (φ n) z,j (u (φ n) z))) (0:P))
      atTop (𝓝 (fderiv ℝ g (0:P)))
  observer_center_lower : (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖
  coordinate_center_nonzero : fderiv ℝ (fun z=>W.chart ((g z).1,W.v z)) (0:P)≠0
  genuine_local_separation : ∃ z∈ball (0:P) (B.domainRadius/32),
    g z≠g 0 ∧ ((g z).1,W.v z)≠((g 0).1,W.v 0) ∧ W.chart ((g z).1,W.v z)≠W.chart ((g 0).1,W.v 0)

theorem NativeBishopActualSmallSignedCRWindow.original_origin_from_actual_observed_lower
    {j : M→V} (hj : ContMDiff IE IV ∞ j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→G}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g (0:P)}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    (hLower : ∀ᶠ n in atTop,(1:ℝ)/2≤‖fderiv ℝ (fun z=>(a n z,j (u n z))) (0:P)‖) :
    ∃ (φ : ℕ→ℕ) (D : P→P→L[ℝ]F),NativeBishopOriginalOriginNonconstant B φ D := by
  let f₀ := fun z=>W.chart ((g z).1,W.v z)
  let γ := B.domainRadius/32
  let Ψ := nativeBishopTrueChartObservation j W.chart
  have hγ : 0<γ := div_pos B.domain_pos (by norm_num)
  have hz₀ : (0:P)∈ball 0 γ := mem_ball_self hγ
  have hγW : γ<W.radius := (by dsimp [γ]; linarith [B.domain_pos] : γ<B.domainRadius).trans B.domain_inside
  obtain ⟨φ,D,hD,_,hSigned⟩ := B.same_real_chart_local_C1_limit hη
  obtain ⟨hChain,hT⟩ := B.actual_origin_observer_chain_and_limit hj hD
  have hNorm : (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ :=
    isClosed_Ici.mem_of_tendsto (continuous_norm.continuousAt.tendsto.comp hT)
      (hD.strict_subsequence.tendsto_atTop.eventually hLower)
  have hNonzero : fderiv ℝ g (0:P)≠0 := by
    intro h
    rw [h,norm_zero] at hNorm
    linarith
  have hDn : D 0≠0 := by
    intro hn
    exact hNonzero (by simpa [hn] using hChain.fderiv)
  have hCoord : fderiv ℝ f₀ (0:P)≠0 := by
    rw [(hD.actual_derivative 0 hz₀).fderiv]
    exact hDn
  have hSep : ∃ z∈ball (0:P) γ,g z≠g 0 := by
    by_contra! h
    have hLoc : g =ᶠ[𝓝 (0:P)] (fun _ : P=>g 0) := by
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      exact h z hz
    exact hNonzero ((hasFDerivAt_const (g 0) (0:P)).congr_of_eventuallyEq hLoc).fderiv
  obtain ⟨z,hz,hzG⟩ := hSep
  have hRecover (y : P) (hy : y∈ball 0 γ) : Ψ (f₀ y)=g y := by
    have hyW : y∈closedBall 0 W.radius := ball_subset_closedBall (ball_subset_ball hγW.le hy)
    change nativeBishopTrueChartObservation j W.chart (W.chart ((g y).1,W.v y))=g y
    rw [native_bishop_true_chart_observation_on_source j W.chart _ (W.limit_true_window y hyW).1,
      W.exact_v y,Prod.mk.eta]
  refine ⟨φ,D,hD,hSigned,hChain,hT,hNorm,hCoord,z,hz,hzG,?_,?_⟩
  · intro h
    exact hzG (Prod.ext (congrArg (fun y : ℝ×M=>y.1) h) ((W.exact_v z).symm.trans
      ((congrArg (fun y : ℝ×M=>j y.2) h).trans (W.exact_v 0))))
  · intro h
    exact hzG ((hRecover z hz).symm.trans ((congrArg Ψ h).trans (hRecover 0 hz₀)))

#print axioms NativeBishopActualSmallSignedCRWindow.original_origin_from_actual_observed_lower
end CannasHarness.Smooth.Ch11HoferNativeBubble
