import CannasHarness.Chapter23ActualCircleAdaptedLocalIFT
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Cannas §23.1 b007: the concrete η coordinates in a genuinely
constructed ambient chart are pullbacks of the supplied actual local
orbit-quotient coordinates. No new quotient atlas is assumed or built. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleAdaptedQuotientEta
open Ch23CircleAdaptedLocalIFT

abbrev ZeroFiber (μ : Amb → ℝ) := {x : Amb // μ x = 0}

variable {G : Type} [Group G]
  (μ : Amb → ℝ) [MulAction G (ZeroFiber μ)]

abbrev ActualQuotient := Quotient (MulAction.orbitRel G (ZeroFiber μ))

/-- The actual orbit-space projection, not an abstract surrogate. -/
def q : ZeroFiber μ → ActualQuotient (G := G) μ :=
  Quotient.mk (MulAction.orbitRel G (ZeroFiber μ))

private theorem q_action (g : G) (x : ZeroFiber μ) :
    q (G := G) μ (g • x) = q (G := G) μ x := Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)

variable (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u p : Amb) (hp : μ p = 0)
  (h : AdaptedLocalResult flow s μ u p)

/-- The time and transverse coordinate pair of an actual point
of the literal zero level in the existing ambient chart. -/
def paramsAtZero (x : ZeroFiber μ) : ℝ × Eta := ((h.c x.val).1,(h.c x.val).2.2)

private theorem paramsAtZero_continuous :
    Tendsto (paramsAtZero μ flow s u p h) (𝓝 (⟨p,hp⟩ : ZeroFiber μ)) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ZeroFiber μ ↦ h.c x.val) ⟨p,hp⟩ :=
    (show ContinuousAt h.c ((⟨p,hp⟩ : ZeroFiber μ).val) from h.smooth_here.continuousAt).comp
      continuousAt_subtype_val
  have ht : ContinuousAt (paramsAtZero μ flow s u p h) ⟨p,hp⟩ :=
    hc.fst.prodMk hc.snd.snd
  have h0 : paramsAtZero μ flow s u p h ⟨p,hp⟩ = 0 := by
    change ((h.c p).1,(h.c p).2.2) = 0
    rw [h.center]
    rfl
  exact h0 ▸ ht

/-- Every sufficiently close original level point is recovered by
literally sweeping its transverse label for its actual coordinate
time. This uses the constructed inverse on the zero hyperplane. -/
theorem actual_zero_point_recovers_sweep :
    (fun x : ZeroFiber μ ↦ flow ((paramsAtZero μ flow s u p h x).1,
      s (paramsAtZero μ flow s u p h x).2)) =ᶠ[𝓝 (⟨p,hp⟩ : ZeroFiber μ)]
    (Subtype.val : ZeroFiber μ → Amb) := by
  let f := paramsAtZero μ flow s u p h
  have h0 := paramsAtZero_continuous μ flow s u p hp h
  have hh := h.genuine_zero_inverse.comp_tendsto h0
  have hs : ∀ᶠ x : ZeroFiber μ in 𝓝 (⟨p,hp⟩ : ZeroFiber μ), x.val ∈ h.c.source :=
    continuousAt_subtype_val.preimage_mem_nhds (h.c.open_source.mem_nhds h.mem_center)
  filter_upwards [hh,hs] with x hx hsource
  have hm : (h.c x.val).2.1 = 0 := (h.moment_here x.val hsource).trans x.property
  have hcoords : ((f x).1, ((0 : ℝ),(f x).2)) = h.c x.val := by
    change ((h.c x.val).1,((0 : ℝ),(h.c x.val).2.2)) = h.c x.val
    exact Prod.ext rfl (Prod.ext hm.symm rfl)
  change h.c.symm ((f x).1, (0,(f x).2)) = flow ((f x).1,s (f x).2) at hx
  rw [hcoords,h.c.left_inv hsource] at hx
  exact hx.symm

/-- The original quotient coordinate chart is pulled back by the
literal orbit projection on the actual zero level. The quotient
chart and its original section labels are supplied; invariance
of the projection is derived from the original orbit relation. -/
theorem actual_eta_is_original_quotient_coordinate
    (γ : ℝ → G) (s₀ : Eta → ZeroFiber μ)
    (κ : OpenPartialHomeomorph (ActualQuotient (G := G) μ) Eta)
    (hκs : ∀ᶠ y : Eta in 𝓝 0, q μ (s₀ y) ∈ κ.source ∧ κ (q μ (s₀ y)) = y)
    (hAct : (fun z : ℝ × Eta ↦ ((γ z.1 • s₀ z.2 : ZeroFiber μ)).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s z.2)) :
    ∀ᶠ x : ZeroFiber μ in 𝓝 (⟨p,hp⟩ : ZeroFiber μ),
      q μ x ∈ κ.source ∧ (h.c x.val).2.2 = κ (q μ x) := by
  let f := paramsAtZero μ flow s u p h
  have hf := paramsAtZero_continuous μ flow s u p hp h
  have hf2 : Tendsto (Prod.snd ∘ f) (𝓝 (⟨p,hp⟩ : ZeroFiber μ)) (𝓝 0) := by
    have hs : Tendsto (Prod.snd : ℝ × Eta → Eta) (𝓝 0) (𝓝 0) := continuousAt_snd
    exact hs.comp hf
  have hAct' := hAct.comp_tendsto hf
  have hκs' := hf2.eventually hκs
  filter_upwards [hAct',hκs',actual_zero_point_recovers_sweep μ flow s u p hp h]
    with x hx hκ htrue
  have hpoint : (γ (f x).1 • s₀ (f x).2 : ZeroFiber μ) = x :=
    Subtype.ext (hx.trans htrue)
  have he : q (G := G) μ x = q (G := G) μ (s₀ (f x).2) :=
    (congrArg (q (G := G) μ) hpoint.symm).trans (q_action μ (γ (f x).1) (s₀ (f x).2))
  rw [he]
  exact ⟨hκ.1, hκ.2.symm⟩

#print axioms actual_zero_point_recovers_sweep
#print axioms actual_eta_is_original_quotient_coordinate
end CannasHarness.Ch23CircleAdaptedQuotientEta
