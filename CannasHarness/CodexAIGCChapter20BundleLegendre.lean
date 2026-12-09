import CannasHarness.CodexAIGCMechanics
import CannasHarness.CodexAIGCChapter19ManifoldAction
import CannasHarness.CodexAIGCChapter20StabilityImage

/-! # The Legendre map on the total bundles
Cannas da Silva §20.3, physical PDF 131:b001 (printed p. 123).
We construct the actual total map and its set-level bijectivity under the
printed fiber hypotheses. Joint regularity in the base is not asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch20Bundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)

/-- The actual fiber function, not a base derivative of the Lagrangian. -/
def fiberLagrangian (F : TangentBundle I M → ℝ) (p : M) : E → ℝ :=
  fun v ↦ F ⟨p, v⟩

/-- The printed total-bundle map, preserving the base and applying the
existing Legendre transform on that fiber. -/
def bundleLegendre (F : TangentBundle I M → ℝ) :
    TangentBundle I M → CotangentBundle E M :=
  fun v ↦ ⟨v.proj, Legendre.transform (V := E) (fiberLagrangian F v.proj) v.snd⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem bundleLegendre_proj (F : TangentBundle I M → ℝ)
    (v : TangentBundle I M) : (bundleLegendre F v).proj = v.proj := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The total map specializes to the project's existing phase lift on
the full derivative of a curve. -/
theorem bundleLegendre_eq_legendreLift (F : TangentBundle I M → ℝ)
    (γ : ℝ → M) (t : ℝ) :
    bundleLegendre F ⟨γ t, mfderiv 𝓘(ℝ,ℝ) I γ t (show ℝ from 1)⟩ =
      legendreLift F γ t := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The new total map also applies to the actual interval velocity lift.
At interior time its use equals the existing lift with full derivative. -/
theorem bundleLegendre_velocityLift_eq_legendreLift (F : TangentBundle I M → ℝ)
    (γ : ℝ → M) {a b t : ℝ} (ht : t ∈ Ioo a b) :
    bundleLegendre F (Variation.Ch19.velocityLift (E := E) γ a b t) =
      legendreLift F γ t := by
  unfold Variation.Ch19.velocityLift
  rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact bundleLegendre_eq_legendreLift F γ t

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Fiberwise strict convexity and full stability yield literal
bijection of the total spaces, without assuming smoothness of its inverse. -/
theorem bundleLegendre_bijective (F : TangentBundle I M → ℝ)
    (hF : ∀ p : M, Legendre.HessianPositive (fiberLagrangian F p))
    (hS : ∀ p : M, Legendre.stabilitySet (fiberLagrangian F p) = univ) :
    Function.Bijective (bundleLegendre F) := by
  constructor
  · rintro ⟨p, u⟩ ⟨q, v⟩ he
    have hpq := congrArg (fun a : CotangentBundle E M ↦ a.proj) he
    change p = q at hpq
    subst q
    have hm := congrArg (fun a : CotangentBundle E M ↦ (show E →L[ℝ] ℝ from a.snd)) he
    have hv : u = v := Legendre.Ch20.transform_injective _ (hF p) hm
    cases hv
    rfl
  · rintro ⟨p, ell⟩
    have hmem : (show E →L[ℝ] ℝ from ell) ∈ Legendre.stabilitySet (fiberLagrangian F p) := by
      rw [hS]
      exact mem_univ _
    obtain ⟨v, hv⟩ := Legendre.Ch20.mem_range_transform_of_stable _ (hF p) ell hmem
    refine ⟨⟨p, v⟩, ?_⟩
    change (⟨p, Legendre.transform (V := E) (fiberLagrangian F p) v⟩ : CotangentBundle E M) = ⟨p,ell⟩
    rw [hv]

#print axioms fiberLagrangian
#print axioms bundleLegendre
#print axioms bundleLegendre_proj
#print axioms bundleLegendre_eq_legendreLift
#print axioms bundleLegendre_velocityLift_eq_legendreLift
#print axioms bundleLegendre_bijective
end CannasHarness.Smooth.Ch20Bundle
