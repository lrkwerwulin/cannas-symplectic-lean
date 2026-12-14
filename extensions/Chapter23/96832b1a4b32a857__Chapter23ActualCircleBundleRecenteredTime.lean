import CannasHarness.Chapter23ActualCircleBundleCocycle

/-! Cannas §23.2, printed p.145 b001: an actual phase recentering
removes the need for the second representative itself to lie in
the first genuine adapted neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Filter Set Function
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleRecenteredTime
open Ch23CircleLocalTimeLift Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta
  Ch23CircleBundleCocycle Smooth.Chapter23NativeAddCircleAtlas

variable {P : ℝ} {μ : Amb → ℝ} [MulAction (RealCircle P) (ZeroFiber μ)]

private theorem q_smul (g : RealCircle P) (x : ZeroFiber μ) :
    q (G := RealCircle P) μ (g • x) = q (G := RealCircle P) μ x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)

/-- The constant native group element transporting the first
representative to the second at the specified central base point. -/
def centerTransport (A B : RestrictedSection P μ) (y₀ : Eta) : RealCircle P :=
  Multiplicative.ofAdd (phase A B y₀)

variable [MulAction (RealCircle P) Amb]

/-- Read the original first θ after the *actual* fixed inverse phase
translates the second section back to the first center. Add one genuine
real representative of the fixed central phase. This is not a real
logarithm defined globally on the original circle. -/
def recenteredOverlapTime (A B : RestrictedSection P μ) (θ : Amb → ℝ) (y₀ y : Eta) : ℝ :=
  Quotient.out (phase A B y₀) +
    θ ((centerTransport A B y₀)⁻¹ • (B.representative (change A B y)).val)

private theorem realTimeClass_add (P t s : ℝ) :
    realTimeClass P (t+s) = realTimeClass P t * realTimeClass P s :=
  congrArg Multiplicative.ofAdd (AddCircle.coe_add P t s)

/-- The original smooth phase germ is obtained at possibly distant
representatives in the same actual orbit. Only the first representative
must lie in its own good open window. The second true section, the true
coordinate change, and the original ambient fixed-phase translation
must be smooth at the indicated points. The subgroup action on the
literal level is the restriction of the supplied actual ambient action. -/
theorem actual_recentered_time_and_native_phase (A B : RestrictedSection P μ)
    (hP : 0 < P) (θ : Amb → ℝ) (y₀ : Eta) (hy₀ : y₀ ∈ overlap A B)
    (V : Set (ZeroFiber μ)) (hV : IsOpen V) (hIn : A.representative y₀ ∈ V)
    (hLocal : ∀ x ∈ V, q (G := RealCircle P) μ x ∈ A.chart.source ∧
      x = realTimeClass P (θ x.val) • A.representative (A.chart (q (G := RealCircle P) μ x)))
    (hRestrict : ∀ (g : RealCircle P) (x : ZeroFiber μ), (g • x).val = g • x.val)
    (hTheta : ContDiffAt ℝ ∞ θ (A.representative y₀).val)
    (hT : ContDiffAt ℝ ∞ (change A B) y₀)
    (hB : ContDiffAt ℝ ∞ (fun z : Eta ↦ (B.representative z).val) (change A B y₀))
    (hMove : ContDiffAt ℝ ∞ (fun x : Amb ↦ (centerTransport A B y₀)⁻¹ • x)
      (B.representative (change A B y₀)).val)
    (hFree : ∀ y ∈ overlap A B, ∀ g : RealCircle P,
      g • A.representative y = A.representative y → g = 1) :
    letI := actualAddCircleChartedSpace P hP
    let τ := recenteredOverlapTime A B θ y₀
    ContDiffAt ℝ ∞ τ y₀ ∧
      (∀ᶠ y in 𝓝 y₀, y ∈ overlap A B ∧
        realTimeClass P (τ y) • A.representative y = B.representative (change A B y)) ∧
      ContMDiffAt 𝓘(ℝ,Eta) 𝓘(ℝ,ℝ) ∞ (phase A B) y₀ := by
  letI := actualAddCircleChartedSpace P hP
  let g₀ := centerTransport A B y₀
  let t₀ : ℝ := Quotient.out (phase A B y₀)
  let X : Eta → ZeroFiber μ := fun y ↦ g₀⁻¹ • B.representative (change A B y)
  let Y : Eta → Amb := fun y ↦ g₀⁻¹ • (B.representative (change A B y)).val
  let τ := recenteredOverlapTime A B θ y₀
  have hXVal : ∀ y : Eta, (X y).val = Y y := fun y ↦ hRestrict _ _
  have hX0 : X y₀ = A.representative y₀ := by
    change g₀⁻¹ • B.representative (change A B y₀) = _
    rw [← phase_acts A B hy₀]
    exact inv_smul_smul _ _
  have hY0 : Y y₀ = (A.representative y₀).val :=
    (hXVal y₀).symm.trans (congrArg Subtype.val hX0)
  have hYc : ContDiffAt ℝ ∞ Y y₀ := hMove.comp y₀ (hB.comp y₀ hT)
  have hθ' : ContDiffAt ℝ ∞ θ (Y y₀) := hY0.symm ▸ hTheta
  have hTime : ContDiffAt ℝ ∞ τ y₀ := contDiffAt_const.add (hθ'.comp y₀ hYc)
  have hXc : ContinuousAt X y₀ := by
    apply (Topology.IsInducing.subtypeVal.continuousAt_iff).2
    exact hYc.continuousAt.congr_of_eventuallyEq (Eventually.of_forall hXVal)
  have hXV : ∀ᶠ y in 𝓝 y₀, X y ∈ V :=
    hXc.preimage_mem_nhds (hV.mem_nhds (hX0.symm ▸ hIn))
  have hGP : realTimeClass P t₀ = g₀ :=
    congrArg Multiplicative.ofAdd (QuotientAddGroup.out_eq' (phase A B y₀))
  have hGood : ∀ᶠ y in 𝓝 y₀, y ∈ overlap A B ∧
      realTimeClass P (τ y) • A.representative y = B.representative (change A B y) := by
    filter_upwards [(overlap_open A B).mem_nhds hy₀,hXV] with y hy hx
    have hh : y ∈ A.chart.symm.source ∩ A.chart.symm ⁻¹' B.chart.source := by
      have h := hy.1
      rwa [change,OpenPartialHomeomorph.trans_source] at h
    have hqB : q (G := RealCircle P) μ (B.representative (change A B y)) =
        B.chart.symm (B.chart (A.chart.symm y)) := B.section_at _ hy.2.2
    have hqX : q (G := RealCircle P) μ (X y) = A.chart.symm y :=
      (q_smul _ _).trans (hqB.trans (B.chart.left_inv hh.2))
    have hA : A.chart (q (G := RealCircle P) μ (X y)) = y := by
      rw [hqX,A.chart.right_inv hh.1]
    have hFormula := (hLocal (X y) hx).2
    rw [hA,hXVal y] at hFormula
    refine ⟨hy,?_⟩
    change realTimeClass P (t₀ + θ (Y y)) • A.representative y = _
    rw [realTimeClass_add,hGP,mul_smul,← hFormula]
    exact smul_inv_smul _ _
  have hWitness : ∀ᶠ y in 𝓝 y₀, y ∈ overlap A B ∧
      (∀ g : RealCircle P, g • A.representative y = A.representative y → g = 1) ∧
      realTimeClass P (τ y) • A.representative y = B.representative (change A B y) := by
    filter_upwards [hGood] with y hy
    exact ⟨hy.1,hFree y hy.1,hy.2⟩
  exact ⟨hTime,hGood,actual_phase_smooth_of_local_time A B hP τ hTime hWitness⟩

#print axioms actual_recentered_time_and_native_phase
end CannasHarness.Ch23CircleBundleRecenteredTime
