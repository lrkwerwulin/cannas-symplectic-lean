import CannasHarness.Chapter23ActualCircleLocalTimeLift
import CannasHarness.Chapter23ActualAddCircleAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The genuine circle-valued change of local sections of the
original level quotient (Cannas §23.2, printed p.145 b001).
Work on the actual restricted open overlap, with the original
free action. No global real logarithm is chosen. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
noncomputable section
open Filter Set Function IsManifold
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleCocycle
open Ch23CircleLocalTimeLift Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta
open Smooth.Chapter23NativeAddCircleAtlas

variable (P : ℝ) (μ : Amb → ℝ) [MulAction (RealCircle P) (ZeroFiber μ)]

/-- Genuine open-coordinate data for a section of the literal quotient.
The section need only be a right inverse on its actual open restriction. -/
structure RestrictedSection where
  chart : OpenPartialHomeomorph (ActualQuotient (G := RealCircle P) μ) Eta
  domain : Set Eta
  open_domain : IsOpen domain
  in_target : domain ⊆ chart.target
  representative : Eta → ZeroFiber μ
  section_at : ∀ y ∈ domain, q (G := RealCircle P) μ (representative y) = chart.symm y

variable {P μ}
local notation "π₀" => (q (G := RealCircle P) μ)

abbrev change (A B : RestrictedSection P μ) : OpenPartialHomeomorph Eta Eta :=
  A.chart.symm.trans B.chart

def overlap (A B : RestrictedSection P μ) : Set Eta :=
  (change A B).source ∩ (A.domain ∩ (change A B) ⁻¹' B.domain)

theorem overlap_open (A B : RestrictedSection P μ) : IsOpen (overlap A B) := by
  rw [overlap,Set.inter_left_comm]
  exact A.open_domain.inter ((change A B).continuousOn.isOpen_inter_preimage
    (change A B).open_source B.open_domain)

private theorem change_inv (A B : RestrictedSection P μ) {y : Eta}
    (h : y ∈ (change A B).source) : B.chart.symm (change A B y) = A.chart.symm y := by
  have hh : y ∈ A.chart.symm.source ∩ A.chart.symm ⁻¹' B.chart.source := by
    rwa [change,OpenPartialHomeomorph.trans_source] at h
  exact B.chart.left_inv hh.2

private theorem phase_exists (A B : RestrictedSection P μ) {y : Eta} (hy : y ∈ overlap A B) :
    ∃ g : RealCircle P, g • A.representative y = B.representative (change A B y) := by
  have hA : π₀ (A.representative y) = A.chart.symm y := A.section_at y hy.2.1
  have hB : π₀ (B.representative (change A B y)) = B.chart.symm (change A B y) :=
    B.section_at _ hy.2.2
  have hEq : π₀ (B.representative (change A B y)) = π₀ (A.representative y) :=
    hB.trans ((change_inv A B hy.1).trans hA.symm)
  exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hEq))

/-- The original group element, written in its actual additive-quotient
carrier. Outside the restricted overlap its value is unused. -/
def phase (A B : RestrictedSection P μ) (y : Eta) : AddCircle P := by
  classical
  exact if h : y ∈ overlap A B then Multiplicative.toAdd (Classical.choose (phase_exists A B h)) else 0

theorem phase_acts (A B : RestrictedSection P μ) {y : Eta} (hy : y ∈ overlap A B) :
    (Multiplicative.ofAdd (phase A B y) : RealCircle P) • A.representative y =
      B.representative (change A B y) := by
  classical
  simpa only [phase,dif_pos hy,ofAdd_toAdd] using
    (Classical.choose_spec (phase_exists A B hy))

private theorem phase_unique_on_point {x : ZeroFiber μ}
    (hf : ∀ g : RealCircle P, g • x = x → g = 1)
    {a b : AddCircle P}
    (h : (Multiplicative.ofAdd a : RealCircle P) • x = (Multiplicative.ofAdd b : RealCircle P) • x) :
    a = b := by
  let A := (Multiplicative.ofAdd a : RealCircle P)
  let B := (Multiplicative.ofAdd b : RealCircle P)
  have hfix : (B⁻¹ * A) • x = x := by rw [mul_smul,h,inv_smul_smul]
  have hEq : A = B := by
    calc
      A = B * (B⁻¹ * A) := by simp
      _ = B := by rw [hf _ hfix,mul_one]
  exact congrArg Multiplicative.toAdd hEq

/-- Every actual real lift of the change gives the same original phase. -/
theorem phase_eq_any_real_lift (A B : RestrictedSection P μ) {y : Eta} (hy : y ∈ overlap A B)
    (hf : ∀ g : RealCircle P, g • A.representative y = A.representative y → g = 1)
    {t : ℝ} (ht : realTimeClass P t • A.representative y =
      B.representative (change A B y)) : phase A B y = (t : AddCircle P) :=
  phase_unique_on_point hf ((phase_acts A B hy).trans ht.symm)

/-- The common restriction of the three original coordinate windows,
written in the first chart's coordinates. -/
def tripleOverlap (A B C : RestrictedSection P μ) : Set Eta :=
  overlap A B ∩ (overlap A C ∩ (change A B) ⁻¹' overlap B C)

theorem tripleOverlap_open (A B C : RestrictedSection P μ) : IsOpen (tripleOverlap A B C) := by
  rw [tripleOverlap,Set.inter_left_comm]
  have hC : ContinuousOn (change A B : Eta → Eta) (overlap A B) :=
    (change A B).continuousOn.mono fun _ h ↦ h.1
  exact (overlap_open A C).inter
    (hC.isOpen_inter_preimage (overlap_open A B) (overlap_open B C))

/-- On the same genuine triple overlap both the base chart changes
and the original group phases satisfy the exact cocycle. -/
theorem actual_bundle_triple_cocycle (A B C : RestrictedSection P μ)
    {y : Eta} (hy : y ∈ tripleOverlap A B C)
    (hf : ∀ g : RealCircle P, g • A.representative y = A.representative y → g = 1) :
    change B C (change A B y) = change A C y ∧
      phase B C (change A B y) + phase A B y = phase A C y := by
  have hBase : change B C (change A B y) = change A C y :=
    congrArg (C.chart : _ → Eta) (change_inv A B hy.1.1)
  refine ⟨hBase,phase_unique_on_point hf ?_⟩
  change ((Multiplicative.ofAdd (phase B C (change A B y)) : RealCircle P) *
      Multiplicative.ofAdd (phase A B y)) • A.representative y = _
  rw [mul_smul,phase_acts A B hy.1,phase_acts B C hy.2.2,hBase,phase_acts A C hy.2.1]

/-- The actual bundle change including its fiber coordinate, not just the
base chart change. In additive notation it subtracts the phase. -/
theorem actual_bundle_switch_fiber_coordinate (A B : RestrictedSection P μ)
    {y : Eta} (hy : y ∈ overlap A B) (h : AddCircle P) :
    (Multiplicative.ofAdd (h - phase A B y) : RealCircle P) •
        B.representative (change A B y) =
      (Multiplicative.ofAdd h : RealCircle P) • A.representative y := by
  rw [← phase_acts A B hy,← mul_smul]
  exact congrArg (fun a : AddCircle P ↦ (Multiplicative.ofAdd a : RealCircle P) • A.representative y)
    (sub_add_cancel h (phase A B y))

private theorem native_circle_projection_smooth (P : ℝ) (hP : 0 < P) (t : ℝ) :
    letI := actualAddCircleChartedSpace P hP
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun v : ℝ ↦ (v : AddCircle P)) t := by
  letI := actualAddCircleChartedSpace P hP
  letI := actualAddCircle_isManifold P hP
  let e := actualCircleWindow P hP (t-P/2)
  have hx : t ∈ e.source := by
    change t ∈ Ioo (t-P/2) (t-P/2+P)
    exact ⟨by linarith,by linarith⟩
  have he : e.symm ∈ maximalAtlas 𝓘(ℝ,ℝ) ∞ (AddCircle P) :=
    subset_maximalAtlas (actualAddCircleWindow_mem_atlas P hP (t-P/2))
  have hs : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (e.symm.symm : ℝ → AddCircle P) t :=
    contMDiffAt_symm_of_mem_maximalAtlas he hx
  rw [OpenPartialHomeomorph.symm_symm] at hs
  have heq : (e : ℝ → AddCircle P) = fun v : ℝ ↦ (v : AddCircle P) :=
    funext (actualCircleWindow_apply P hP (t-P/2))
  rw [heq] at hs
  exact hs

/-- A genuine actual real-time germ, such as the time provided by the
constructed adapted overlap, verifies native group-valued smoothness of
the same unique phase. It is not assumed to be a global lift. -/
theorem actual_phase_smooth_of_local_time {y : Eta} (A B : RestrictedSection P μ)
    (hP : 0 < P) (τ : Eta → ℝ) (hτ : ContDiffAt ℝ ∞ τ y)
    (hLocal : ∀ᶠ z in 𝓝 y, z ∈ overlap A B ∧
      (∀ g : RealCircle P, g • A.representative z = A.representative z → g = 1) ∧
      realTimeClass P (τ z) • A.representative z = B.representative (change A B z)) :
    letI := actualAddCircleChartedSpace P hP
    ContMDiffAt 𝓘(ℝ,Eta) 𝓘(ℝ,ℝ) ∞ (phase A B) y := by
  letI := actualAddCircleChartedSpace P hP
  have hEq : (fun z ↦ (τ z : AddCircle P)) =ᶠ[𝓝 y] phase A B := by
    filter_upwards [hLocal] with z hz
    exact (phase_eq_any_real_lift A B hz.1 hz.2.1 hz.2.2).symm
  exact ((native_circle_projection_smooth P hP (τ y)).comp y hτ.contMDiffAt).congr_of_eventuallyEq hEq.symm

open Ch23CircleLocalReducedSmooth

/-- Install the original adapted time from the actual first ambient
chart as the same native transition, on the two genuine restrictions.
The second representative is required to lie in the first native
window, not merely to project into the first quotient chart. -/
theorem actual_adapted_phase_smooth (A B : RestrictedSection P μ)
    (flow : ℝ × Amb → Amb) (s₁ s₂ : Eta → Amb)
    (u₁ p₁ u₂ p₂ : Amb) (hp₁ : μ p₁ = 0) (hp₂ : μ p₂ = 0)
    (c₁ : AdaptedLocalResult flow s₁ μ u₁ p₁) (c₂ : AdaptedLocalResult flow s₂ μ u₂ p₂)
    (hRep₁ : A.representative = levelSection μ flow s₁ u₁ p₁ hp₁ c₁)
    (hRep₂ : B.representative = levelSection μ flow s₂ u₂ p₂ hp₂ c₂)
    (V : Set (ZeroFiber μ)) (hV : IsOpen V)
    (hIn : (⟨p₂,hp₂⟩ : ZeroFiber μ) ∈ V)
    (hLocal : ∀ x ∈ V, π₀ x ∈ A.chart.source ∧
      x = realTimeClass P (c₁.c x.val).1 • A.representative (A.chart (π₀ x)))
    (hDom₁ : A.chart (π₀ ⟨p₂,hp₂⟩) ∈ A.domain) (hDom₂ : (0 : Eta) ∈ B.domain)
    (hFirst : ContDiffAt ℝ ∞ c₁.c p₂)
    (hT : ContDiffAt ℝ ∞ (change A B) (A.chart (π₀ ⟨p₂,hp₂⟩)))
    (hFree : ∀ y : Eta, ∀ g : RealCircle P, g • A.representative y = A.representative y → g = 1)
    (hP : 0 < P) :
    letI := actualAddCircleChartedSpace P hP
    let y₀ := A.chart (π₀ ⟨p₂,hp₂⟩)
    ContMDiffAt 𝓘(ℝ,Eta) 𝓘(ℝ,ℝ) ∞ (phase A B) y₀ ∧
      phase A B =ᶠ[𝓝 y₀] fun y ↦
        ((c₁.c (ambientSection μ flow s₂ u₂ p₂ c₂ (change A B y))).1 : AddCircle P) := by
  letI := actualAddCircleChartedSpace P hP
  let x₂ : ZeroFiber μ := ⟨p₂,hp₂⟩
  let y₀ := A.chart (π₀ x₂)
  have hR₂ : ∀ᶠ z : Eta in 𝓝 0,
      π₀ (B.representative z) ∈ B.chart.source ∧ B.chart (π₀ (B.representative z)) = z := by
    filter_upwards [B.open_domain.mem_nhds hDom₂] with z hz
    rw [B.section_at z hz]
    exact ⟨B.chart.map_target (B.in_target hz), B.chart.right_inv (B.in_target hz)⟩
  have hT0 : change A B y₀ = 0 := by
    have he := hR₂.self_of_nhds
    rw [hRep₂, levelSection_center] at he
    change B.chart (A.chart.symm (A.chart (π₀ x₂))) = 0
    rw [A.chart.left_inv (hLocal x₂ hIn).1]
    exact he.2
  have hTr : Tendsto (change A B : Eta → Eta) (𝓝 y₀) (𝓝 0) :=
    hT0 ▸ hT.continuousAt
  have hD₂ := hTr.eventually (B.open_domain.mem_nhds hDom₂)
  have hD₁ := A.open_domain.mem_nhds hDom₁
  have hv := hLocal
  simp only [hRep₁] at hv
  have hr := hR₂
  simp only [hRep₂] at hr
  have hfr := hFree
  simp only [hRep₁] at hfr
  obtain ⟨hc,U,hU,hu,hSub,hAll⟩ := actual_local_overlap_time_lift P μ flow s₁ u₁ p₁ hp₁ c₁
    s₂ u₂ p₂ hp₂ c₂ A.chart B.chart V hV hIn hv hr hFirst hT hfr
  let τ := localOverlapTime P μ flow s₁ u₁ p₁ c₁ s₂ u₂ p₂ c₂ A.chart B.chart
  have hWitness : ∀ᶠ z in 𝓝 y₀, z ∈ overlap A B ∧
      (∀ g : RealCircle P, g • A.representative z = A.representative z → g = 1) ∧
      realTimeClass P (τ z) • A.representative z = B.representative (change A B z) := by
    filter_upwards [hU.mem_nhds hu,hD₁,hD₂] with z hz ha hb
    refine ⟨⟨hSub hz,ha,hb⟩,hFree z,?_⟩
    rw [hRep₁,hRep₂]
    exact (hAll z hz).1.symm
  refine ⟨actual_phase_smooth_of_local_time A B hP τ hc hWitness,?_⟩
  filter_upwards [hWitness] with z hz
  exact phase_eq_any_real_lift A B hz.1 hz.2.1 hz.2.2

#print axioms phase_eq_any_real_lift
#print axioms actual_bundle_triple_cocycle
#print axioms actual_bundle_switch_fiber_coordinate
#print axioms actual_phase_smooth_of_local_time
#print axioms actual_adapted_phase_smooth
end CannasHarness.Ch23CircleBundleCocycle
