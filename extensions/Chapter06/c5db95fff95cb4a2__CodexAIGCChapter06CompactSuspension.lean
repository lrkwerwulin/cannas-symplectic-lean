import CannasHarness.CodexAIGCChapter06CompactFlowUniformization
import CannasHarness.CodexAIGCChapter06SuspendedFlowReadout

/-!
# Genuine integration of a cutoff suspension on a compact manifold

Combine the actual compact-support/smooth-germ globalization and
the true scalar clock and product diffeomorphism readout. This
does not assume an integrating isotopy. Remaining providers are
explicit smooth native sections on the open real product and
the actual local chart flow germs of that same field.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch06CompactSuspension

open Ch06CompactFlowUniformization Ch06SuspendedFlowReadout

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ × E)

local instance chartedProd : ChartedSpace (ℝ × E) (ℝ × M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × M)
  infer_instance

local instance productManifold : IsManifold 𝓘(ℝ,ℝ × E) ∞ (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

/-- An actual smooth isotopy for a time-dependent tangent field with
compact support in time, after cutoff of the scalar clock. On the
chosen open time interval containing zero, the cutoff clock is one.
The time-and-space ODE is therefore in the original real parameter. -/
theorem timeDependentIsotopy_of_compactSuspendedGerms
    (b : ℝ → ℝ) (W : ℝ → (x : M) → TangentSpace IE x)
    (hClock : ContMDiff IR 𝓘(ℝ,ℝ).tangent 1 (fun u ↦ (⟨u,b u⟩ : TangentBundle IR ℝ)))
    {a₀ b₀ : ℝ} (h0 : (0 : ℝ) ∈ Ioo a₀ b₀) (hb : ∀ t ∈ Ioo a₀ b₀, b t = 1)
    (a b₁ : ℝ)
    (hZeroB : ∀ t ∉ Icc a b₁, b t = 0)
    (hZeroW : ∀ t ∉ Icc a b₁, ∀ x : M, W t x = 0)
    (hY : ContMDiff IP 𝓘(ℝ,ℝ × E).tangent 1
      (fun z ↦ (⟨z,suspended b W z⟩ : TangentBundle IP (ℝ × M))))
    (hlocal : ∀ z : ℝ × M, Nonempty (LocalFlowGerm (E := ℝ × E) (suspended b W) z)) :
    ∃ ρ : Isotopy E M, ∀ t ∈ Ioo a₀ b₀, ∀ x : M,
      mfderiv IR IE (fun s : ℝ ↦ ρ.atTime s x) t (1 : ℝ) = W t (ρ.atTime t x) := by
  let K : Set (ℝ × M) := Icc a b₁ ×ˢ (univ : Set M)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hZero (z : ℝ × M) (hz : z ∉ K) : suspended b W z = 0 := by
    have ht : z.1 ∉ Icc a b₁ := fun h ↦ hz ⟨h,mem_univ _⟩
    change (b z.1,(show E from W z.1 z.2)) = ((0 : ℝ),(0 : E))
    exact Prod.ext (hZeroB z.1 ht) (hZeroW z.1 ht z.2)
  obtain ⟨Φ,hΦ,hGrp⟩ := globalSmoothFlow_of_compactSupport (suspended b W) hY K hK hZero hlocal
  exact timeDependentIsotopy_of_suspendedFlow b W hClock h0 hb Φ hGrp hΦ

end CannasHarness.Smooth.Ch06CompactSuspension
