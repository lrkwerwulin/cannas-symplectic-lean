import CannasHarness.Chapter06RiemannianActualChartMetric
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The actual raised symplectic operator on the original tangent fibers

The native alternating tensor is continuously curried into the real
dual, and the original metric turns that map into an endomorphism.
No local choice of Riesz coordinates or substitute trivial bundle is used.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21NativePolar
open Ch06RiemannianCoordinates

section Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev NativeTwoForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 2]→L[ℝ] ℝ

private def formOneFlat : (E [⋀^Fin 1]→L[ℝ] ℝ) ≃L[ℝ] Covector E :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv

private theorem formOneFlat_apply (w : E [⋀^Fin 1]→L[ℝ] ℝ) (u : E) :
    formOneFlat w u = w ![u] := by
  let c := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun z : E [⋀^Fin 1]→L[ℝ] ℝ => z ![u]) (c.apply_symm_apply w)

/-- The actual continuous flattening of the full ordered two-form. -/
def hw21FormFlat : NativeTwoForm E →L[ℝ] Gram E :=
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (Covector E)
      formOneFlat.toContinuousLinearMap).comp
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

theorem hw21FormFlat_eval (w : NativeTwoForm E) (u v : E) :
    hw21FormFlat w u v = w ![u,v] :=
  formOneFlat_apply (w.curryLeft u) v

theorem hw21FormFlat_skew (w : NativeTwoForm E) (u v : E) :
    hw21FormFlat w u v = -hw21FormFlat w v u := by
  rw [hw21FormFlat_eval,hw21FormFlat_eval]
  have h := w.toAlternatingMap.map_swap (![v,u]) (show (0 : Fin 2) ≠ 1 by decide)
  have he : (![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  change w ((![v,u] : Fin 2 → E) ∘ Equiv.swap 0 1) = -w ![v,u] at h
  rwa [he] at h

/-- Bilinear form underlying the continuous operator, without changing
its evaluation order. -/
def hw21GramBilin (H : Gram E) : LinearMap.BilinForm ℝ E :=
  { toFun := fun x => (H x).toLinearMap
    map_add' := fun x y => congrArg (fun a : Covector E => a.toLinearMap) (H.map_add x y)
    map_smul' := fun c x => congrArg (fun a : Covector E => a.toLinearMap) (H.map_smul c x) }

theorem hw21GramBilin_eval (H : Gram E) (u v : E) :
    hw21GramBilin H u v = H u v := rfl

variable [FiniteDimensional ℝ E]

/-- The very same bilinear tensor as a continuous real-dual map. -/
def hw21BilinGram (g : LinearMap.BilinForm ℝ E) : Gram E :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] Covector E).toLinearMap.comp g)

theorem hw21BilinGram_eval (g : LinearMap.BilinForm ℝ E) (x y : E) :
    hw21BilinGram g x y = g x y := rfl

/-- Score against the original metric, not a background scalar
product. Positive definiteness proves genuine invertibility. -/
theorem hw21MetricGram_invertible (G : Gram E)
    (hG : ∀ x : E, x ≠ 0 → 0 < G x x) : G.IsInvertible := by
  let g := hw21GramBilin G
  have hg : g.Nondegenerate := by
    constructor
    · intro x hx
      by_contra h
      exact (hG x h).ne' (hx x)
    · intro x hx
      by_contra h
      exact (hG x h).ne' (hx x)
  let L : E ≃ₗ[ℝ] Covector E := (g.toDual hg).trans LinearMap.toContinuousLinearMap
  refine ⟨L.toContinuousLinearEquiv, ?_⟩
  ext x y
  rfl

omit [FiniteDimensional ℝ E] in
/-- Literal musical raising H⁻¹ ∘ Ω on the real endomorphism space. -/
def hw21Raise (G Ω : Gram E) : Op E := G.inverse.comp Ω

omit [FiniteDimensional ℝ E] in
theorem hw21Raise_pair (G Ω : Gram E) (hG : G.IsInvertible) (x y : E) :
    G (hw21Raise G Ω x) y = Ω x y :=
  congrArg (fun a : Covector E => a y) (hG.self_apply_inverse (Ω x))

omit [FiniteDimensional ℝ E] in
/-- Raising the form commutes with the actual isometric transport
between two possibly different metrics and two different forms. -/
theorem hw21Raise_transport {G₀ G₁ Ω₀ Ω₁ : Gram E}
    (h₀ : G₀.IsInvertible) (h₁ : G₁.IsInvertible)
    (d : Op E) (hd : Surjective d)
    (hG : ∀ x y, G₁ (d x) (d y) = G₀ x y)
    (hΩ : ∀ x y, Ω₁ (d x) (d y) = Ω₀ x y) :
    hw21Raise G₁ Ω₁ * d = d * hw21Raise G₀ Ω₀ := by
  apply ContinuousLinearMap.ext
  intro x
  change hw21Raise G₁ Ω₁ (d x) = d (hw21Raise G₀ Ω₀ x)
  apply h₁.injective
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := hd z
  rw [hw21Raise_pair G₁ Ω₁ h₁,hΩ,hG,hw21Raise_pair G₀ Ω₀ h₀]

end Linear

section Native

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

def hw21TangentMetricFlat (G : SmoothRiemannianMetric E M) (p : M) : Gram E :=
  hw21BilinGram (show LinearMap.BilinForm ℝ E from (G.metric p).bilinear)

def hw21TangentFormFlat (w : Form E M 2) (p : M) : Gram E :=
  hw21FormFlat (show NativeTwoForm E from w p)

def hw21TangentA (G : SmoothRiemannianMetric E M) (w : Form E M 2) (p : M) :
    Op E :=
  hw21Raise (hw21TangentMetricFlat G p) (hw21TangentFormFlat w p)

theorem hw21TangentMetricFlat_invertible (G : SmoothRiemannianMetric E M) (p : M) :
    (hw21TangentMetricFlat G p).IsInvertible :=
  hw21MetricGram_invertible _ (G.metric p).positive

/-- The positive metric raises exactly the given signed original Ω,
at the actual basepoint and on its original tangent vectors. -/
theorem hw21TangentA_pair (G : SmoothRiemannianMetric E M) (w : Form E M 2)
    (p : M) (u v : E) :
    (G.metric p).bilinear (hw21TangentA G w p u) v = Form.eval₂ w p u v := by
  have h := hw21Raise_pair (hw21TangentMetricFlat G p) (hw21TangentFormFlat w p)
    (hw21TangentMetricFlat_invertible G p) (show E from u) (show E from v)
  rw [hw21TangentFormFlat,hw21FormFlat_eval] at h
  change (G.metric p).bilinear (hw21TangentA G w p u) v =
    (show NativeTwoForm E from w p) (![u,v] : Fin 2 → E)
  convert h using 1
  rfl

theorem hw21TangentA_skew (G : SmoothRiemannianMetric E M) (w : Form E M 2)
    (p : M) (u v : E) :
    (G.metric p).bilinear (hw21TangentA G w p u) v =
      -(G.metric p).bilinear u (hw21TangentA G w p v) := by
  rw [(G.metric p).symmetric u (hw21TangentA G w p v),hw21TangentA_pair,hw21TangentA_pair]
  have h := hw21FormFlat_skew (show NativeTwoForm E from w p) (show E from u) (show E from v)
  rw [hw21FormFlat_eval,hw21FormFlat_eval] at h
  change (show NativeTwoForm E from w p) (![u,v] : Fin 2 → E) =
    -(show NativeTwoForm E from w p) (![v,u] : Fin 2 → E)
  exact h

theorem hw21TangentA_injective (G : SmoothRiemannianMetric E M) {w : Form E M 2}
    (hW : w.IsNondegenerate) (p : M) : Injective (hw21TangentA G w p) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  apply hW p x
  intro y
  rw [← hw21TangentA_pair G w p, hx, map_zero]
  rfl

end Native

#print axioms hw21FormFlat_eval
#print axioms hw21FormFlat_skew
#print axioms hw21MetricGram_invertible
#print axioms hw21Raise_transport
#print axioms hw21TangentA_pair
#print axioms hw21TangentA_skew
#print axioms hw21TangentA_injective
end CannasHarness.Smooth.Ch27HW21NativePolar
