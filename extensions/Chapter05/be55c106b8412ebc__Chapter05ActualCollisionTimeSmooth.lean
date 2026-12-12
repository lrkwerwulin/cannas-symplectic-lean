import CannasHarness.Chapter05NonGrazingCollision
import Mathlib.Analysis.Calculus.ImplicitContDiff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ActualCollisionTimeSmooth
open Ch05CompactRayExit Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight
open Ch05OriginalChiCircle Ch05LocalBoundaryDefining Ch05NonGrazingCollision


/-- Nonzero actual scalar covector constructs its native inverse. -/
theorem scalar_linear_isInvertible (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) : L.IsInvertible := by
  have hval (t : ℝ) : L t = t * L 1 := by
    calc
      L t = L (t • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = t • L 1 := L.map_smul t 1
      _ = t * L 1 := rfl
  have hinj : Function.Injective L := by
    intro x y h
    rw [hval x, hval y] at h
    exact mul_right_cancel₀ hL h
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨y / L 1, ?_⟩
    rw [hval, div_mul_cancel₀ _ hL]
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- The ACTUAL globally constructed first positive collision time is
C-infinity along every genuine C-infinity physical incoming family.
Boundary equation, transversality, continuous actual time, and uniqueness
are all derived. There is NO time-selector, transverse derivative, or
local boundary chart premise. The source's one-turn clause is explicit. -/
theorem actual_exitDuration_contDiffAt (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (s : P → InwardPhase K) (x₀ : P)
    (hpos : ContDiffAt ℝ ∞ (fun x => (s x).1.1) x₀)
    (hvel : ContDiffAt ℝ ∞ (fun x => (s x).1.2) x₀) :
    ContDiffAt ℝ ∞ (fun x => exitDuration K hK hs (s x)) x₀ := by
  let τ := exitDuration K hK hs (s x₀)
  let q := exitPoint K hK hs (s x₀)
  obtain ⟨a, ha⟩ : ∃ a, χ a = q := by
    rw [← mem_range, hb]
    exact (exit_spec K hK hs (s x₀)).endpoint
  obtain ⟨W, hW, hWa, ρ, hρsm, hρzero, hρderiv, hchar⟩ :=
    exists_actual_boundary_defining_function K χ hχ hu hb hp hId a
  have hWq : q ∈ W := ha ▸ hWa
  have hρat : ContDiffAt ℝ ∞ ρ q := by
    rw [← ha]; exact hρsm.contDiffAt (hW.mem_nhds hWa)
  let F : P × ℝ → ℝ := fun z => ρ ((s z.1).1.1 + z.2 • (s z.1).1.2)
  have hp' : ContDiffAt ℝ ∞ (fun z : P × ℝ => (s z.1).1.1) (x₀, τ) :=
    ContDiffAt.comp (f := fun z : P × ℝ => z.1) (g := fun x : P => (s x).1.1)
      (x₀, τ) hpos contDiffAt_fst
  have hv' : ContDiffAt ℝ ∞ (fun z : P × ℝ => (s z.1).1.2) (x₀, τ) :=
    ContDiffAt.comp (f := fun z : P × ℝ => z.1) (g := fun x : P => (s x).1.2)
      (x₀, τ) hvel contDiffAt_fst
  have hflight : ContDiffAt ℝ ∞ (fun z : P × ℝ => (s z.1).1.1 + z.2 • (s z.1).1.2) (x₀, τ) :=
    hp'.add (contDiffAt_snd.smul hv')
  have hF : ContDiffAt ℝ ∞ F (x₀, τ) := hρat.comp (x₀, τ) hflight
  have hFzero : F (x₀, τ) = 0 := by
    change ρ q = 0
    rw [← ha]; exact hρzero
  have hactual := actual_exit_equation_derivative K hK hs χ hχ hb hu (s x₀) a ha ρ hρderiv
  have hinc : HasFDerivAt (fun t : ℝ => (x₀, t)) (ContinuousLinearMap.inr ℝ P ℝ) τ := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) x₀ τ).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) τ) using 1
  have hslice := (hF.differentiableAt (by simp)).hasFDerivAt.comp τ hinc
  have hd := (hasFDerivAt_iff_hasDerivAt.mp hslice).unique hactual.1
  have hlin : (fderiv ℝ F (x₀, τ) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible :=
    scalar_linear_isInvertible _ (hd ▸ hactual.2)
  let f := hF.implicitFunction (by simp) hlin
  have hf : ContDiffAt ℝ ∞ f x₀ := hF.contDiffAt_implicitFunction (by simp) hlin
  have hsc : ContinuousAt s x₀ := by
    apply tendsto_subtype_rng.mpr
    exact hpos.continuousAt.prodMk_nhds hvel.continuousAt
  have hτc : ContinuousAt (fun x => exitDuration K hK hs (s x)) x₀ :=
    (continuous_exitDuration K hK hs).continuousAt.comp hsc
  have hqc : ContinuousAt (fun x => exitPoint K hK hs (s x)) x₀ :=
    (continuous_exitPoint K hK hs).continuousAt.comp hsc
  have hstay : ∀ᶠ x in 𝓝 x₀, exitPoint K hK hs (s x) ∈ W :=
    hqc (hW.mem_nhds hWq)
  have hactualzero : ∀ᶠ x in 𝓝 x₀, F (x, exitDuration K hK hs (s x)) = F (x₀, τ) := by
    filter_upwards [hstay] with x hx
    rw [hFzero]
    exact (hchar _ hx).mp (exit_spec K hK hs (s x)).endpoint
  have hpair : Tendsto (fun x => (x, exitDuration K hK hs (s x))) (𝓝 x₀) (𝓝 (x₀, τ)) :=
    tendsto_id.prodMk_nhds hτc
  have huniq := hpair.eventually (hF.eventually_apply_eq_iff_implicitFunction (by simp) hlin)
  apply hf.congr_of_eventuallyEq
  filter_upwards [huniq, hactualzero] with x hx hz
  exact (hx.mp hz).symm

/-- The true first-collision point is smooth too, along the same actual
incoming family. This is the genuine ray endpoint, not a replacement selector. -/
theorem actual_exitPoint_contDiffAt (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (s : P → InwardPhase K) (x₀ : P)
    (hpos : ContDiffAt ℝ ∞ (fun x => (s x).1.1) x₀)
    (hvel : ContDiffAt ℝ ∞ (fun x => (s x).1.2) x₀) :
    ContDiffAt ℝ ∞ (fun x => exitPoint K hK hs (s x)) x₀ :=
  hpos.add ((actual_exitDuration_contDiffAt K hK hs χ hχ hb hu hp hId s x₀ hpos hvel).smul hvel)

/-- Global native smoothness for every genuine globally smooth physical
incoming family, with no implicit time choice in its hypotheses. -/
theorem actual_exitDuration_contDiff (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (s : P → InwardPhase K)
    (hpos : ContDiff ℝ ∞ (fun x => (s x).1.1))
    (hvel : ContDiff ℝ ∞ (fun x => (s x).1.2)) :
    ContDiff ℝ ∞ (fun x => exitDuration K hK hs (s x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact actual_exitDuration_contDiffAt K hK hs χ hχ hb hu hp hId s x hpos.contDiffAt hvel.contDiffAt

theorem actual_exitPoint_contDiff (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (s : P → InwardPhase K)
    (hpos : ContDiff ℝ ∞ (fun x => (s x).1.1))
    (hvel : ContDiff ℝ ∞ (fun x => (s x).1.2)) :
    ContDiff ℝ ∞ (fun x => exitPoint K hK hs (s x)) :=
  hpos.add ((actual_exitDuration_contDiff K hK hs χ hχ hb hu hp hId s hpos hvel).smul hvel)

#print axioms actual_exitDuration_contDiff
#print axioms actual_exitPoint_contDiff
#print axioms scalar_linear_isInvertible
#print axioms actual_exitDuration_contDiffAt
#print axioms actual_exitPoint_contDiffAt
end CannasHarness.Smooth.Ch05ActualCollisionTimeSmooth
