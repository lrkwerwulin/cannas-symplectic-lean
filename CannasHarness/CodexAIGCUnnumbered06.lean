import CannasHarness.CodexAIGCFlow

/-!
# The local two-time flow

Cannas da Silva, §6.1, printed p. 36 (PDF p. 44), with the
author's 2006-version errata. Only a neighborhood of a specified
initial pair is asserted; no completeness/global isotopy is assumed.
The differentiation of forms already lives in `CodexAIGCFlow`.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A time-dependent vector field takes values in the actual tangent fibers. -/
abbrev TimeDependentTangentField :=
  ℝ → (p : M) → TangentSpace 𝓘(ℝ, E) p

/-- Joint smoothness in the time and space coordinates of a smooth atlas. -/
def IsSmoothTimeDependentTangentField (V : TimeDependentTangentField (E := E) (M := M)) :
    Prop :=
  ∀ x : M,
    let e := chartAt E x
    ContDiffOn ℝ ∞ (fun tp : ℝ × E ↦
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm tp.2) (V tp.1 (e.symm tp.2)))
      (Set.univ ×ˢ e.target)

/-- The manifold-valued ODE on an open time interval; no behavior outside
the designated set of times is part of the definition. -/
def SolvesTimeDependentTangentFieldOn
    (V : TimeDependentTangentField (E := E) (M := M)) (I : Set ℝ) (γ : ℝ → M) : Prop :=
  ∀ s ∈ I,
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ) = V s (γ s)

/-- A local flow remembers initial and evaluation times separately. For a
competing solution, uniqueness holds on each common open subinterval containing
the same initial time. Functions outside the displayed rectangle are irrelevant. -/
structure LocalTwoTimeFlowOn
    (V : TimeDependentTangentField (E := E) (M := M)) (I : Set ℝ) (U : Set M) where
  atTime : ℝ → ℝ → M → M
  smooth : ContMDiffOn
    (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
    (fun a : ℝ × ℝ × M ↦ atTime a.1 a.2.1 a.2.2) (I ×ˢ (I ×ˢ U))
  initial : ∀ t ∈ I, ∀ p ∈ U, atTime t t p = p
  solves : ∀ t ∈ I, ∀ p ∈ U, SolvesTimeDependentTangentFieldOn V I (fun s ↦ atTime s t p)
  unique : ∀ a b : ℝ, Ioo a b ⊆ I → ∀ t ∈ Ioo a b, ∀ p ∈ U, ∀ γ : ℝ → M,
    SolvesTimeDependentTangentFieldOn V (Ioo a b) γ → γ t = p →
    ∀ s ∈ Ioo a b, γ s = atTime s t p

/-- The local Picard existence/uniqueness assertion near an arbitrary initial
time and point. This is a theorem statement, not a supplied existence axiom. -/
def localTwoTimeFlowExistenceStatement
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (V : TimeDependentTangentField (E := E) (M := M)) : Prop :=
  IsSmoothTimeDependentTangentField V →
  ∀ (t : ℝ) (p : M), ∃ a b : ℝ, ∃ U : Set M,
    t ∈ Ioo a b ∧ IsOpen U ∧ p ∈ U ∧ Nonempty (LocalTwoTimeFlowOn V (Ioo a b) U)

namespace LocalTwoTimeFlowOn

variable {V : TimeDependentTangentField (E := E) (M := M)}
  {I J : Set ℝ} {U W : Set M}

/-- A smaller time-space rectangle carries the restriction of the same flow. -/
def restrict (Φ : LocalTwoTimeFlowOn V I U) (hJ : J ⊆ I) (hW : W ⊆ U) :
    LocalTwoTimeFlowOn V J W where
  atTime := Φ.atTime
  smooth := Φ.smooth.mono (Set.prod_mono hJ (Set.prod_mono hJ hW))
  initial := fun t ht p hp ↦ Φ.initial t (hJ ht) p (hW hp)
  solves := fun t ht p hp s hs ↦ Φ.solves t (hJ ht) p (hW hp) s (hJ hs)
  unique := fun a b hab t ht p hp γ hγ hγt s hs ↦
    Φ.unique a b (hab.trans hJ) t ht p (hW hp) γ hγ hγt s hs

/-- The formula `ρ_s = ψ_{s,0}` on a local rectangle containing time zero. -/
theorem atInitialZero (Φ : LocalTwoTimeFlowOn V I U) (h0 : 0 ∈ I) {p : M}
    (hp : p ∈ U) :
    Φ.atTime 0 0 p = p ∧ SolvesTimeDependentTangentFieldOn V I (fun s ↦ Φ.atTime s 0 p) :=
  ⟨Φ.initial 0 h0 p hp, Φ.solves 0 h0 p hp⟩

/-- The local composition rule is a consequence of uniqueness. The
intermediate value must lie in the open set of allowed initial points. -/
theorem cocycle_on_Ioo {a b : ℝ} (Φ : LocalTwoTimeFlowOn V (Ioo a b) U)
    {s t u : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hu : u ∈ Ioo a b)
    {p : M} (hp : p ∈ U) (hintermediate : Φ.atTime u t p ∈ U) :
    Φ.atTime s u (Φ.atTime u t p) = Φ.atTime s t p :=
  (Φ.unique a b (fun _ h ↦ h) u hu _ hintermediate (fun v ↦ Φ.atTime v t p)
    (Φ.solves t ht p hp) rfl s hs).symm

end LocalTwoTimeFlowOn
end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.localTwoTimeFlowExistenceStatement
#print axioms CannasHarness.Smooth.LocalTwoTimeFlowOn.restrict
#print axioms CannasHarness.Smooth.LocalTwoTimeFlowOn.atInitialZero
#print axioms CannasHarness.Smooth.LocalTwoTimeFlowOn.cocycle_on_Ioo
