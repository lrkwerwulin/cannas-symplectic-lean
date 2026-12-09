import CannasHarness.CodexAIGCChapter25CurvatureVariation

/-! Cannas §25.4 PDF167:b002–004: pointwise equivariance and horizontality of the directional variation of the actual
curvature on the actual affine line of principal connections. This
does not assert an infinitesimal gauge moment-map identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

open Ch25InvariantWedge
variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B]

/-- The V221 directional derivative, as an actual evaluated quantity. -/
def curvatureVariationEval
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ)
    (p : M) (v : Fin 2 → E) : D :=
  deriv (fun t : ℝ => curvatureMap ψ (curvatureConnectionLine ψ A a t) p v) 0

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hasDerivAt_curvatureVariationEval
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ)
    (p : M) (v : Fin 2 → E) :
    HasDerivAt (fun t : ℝ => curvatureMap ψ (curvatureConnectionLine ψ A a t) p v)
      (curvatureVariationEval ψ A a p v) 0 := by
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  let H := horizontalProjection ψ A.val p
  let N := -((fundamentalCLM ψ p).comp (show E →L[ℝ] D from a.val p))
  let d := exteriorDerivative a.val p ![H (v 0),H (v 1)] +
    exteriorDerivative A.val p ![N (v 0),H (v 1)] + exteriorDerivative A.val p ![H (v 0),N (v 1)]
  have hd₁ := curvature_affineLine_hasDerivAt_zero ψ A a p (v 0) (v 1)
  have hd : HasDerivAt (fun t : ℝ => curvatureMap ψ (curvatureConnectionLine ψ A a t) p v) d 0 :=
    hd₁.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => congrArg (curvatureMap ψ
      (curvatureConnectionLine ψ A a t) p) hv))
  unfold curvatureVariationEval
  rw [hd.deriv]
  exact hd

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem curvatureVariationEval_horizontal
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ) (p : M) (v : Fin 2 → E)
    (i : Fin 2) (hv : v i ∈ verticalSpace (E := E) (F := F) π p) :
    curvatureVariationEval ψ A a p v = 0 := by
  have he (t : ℝ) : curvatureMap ψ (curvatureConnectionLine ψ A a t) p v = 0 :=
    (curvatureMapInvariant ψ π hπ (curvatureConnectionLine ψ A a t)).property.1 p v i hv
  exact (hasDerivAt_curvatureVariationEval ψ A a p v).unique
    ((hasDerivAt_const (0 : ℝ) (0 : D)).congr_of_eventuallyEq (Filter.Eventually.of_forall he))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem curvatureVariationEval_equivariant
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ)
    (g : G) (p : M) (v : Fin 2 → E) :
    let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    curvatureVariationEval ψ A a (ψ.action g p) (fun i => dg (v i)) =
      adjointCLM (D := D) g (curvatureVariationEval ψ A a p v) := by
  let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  let L := adjointCLM (D := D) g
  let a₁ := fun t : ℝ => curvatureMap ψ (curvatureConnectionLine ψ A a t) (ψ.action g p)
    (fun i => dg (v i))
  let a₀ := fun t : ℝ => curvatureMap ψ (curvatureConnectionLine ψ A a t) p v
  have he (t : ℝ) : a₁ t = L (a₀ t) :=
    DFunLike.congr_fun (curvature_structure_equivariant ψ g (curvatureConnectionLine ψ A a t) p) v
  have h₀ := hasDerivAt_curvatureVariationEval ψ A a p v
  have h₁ := hasDerivAt_curvatureVariationEval ψ A a (ψ.action g p) (fun i => dg (v i))
  have hL : HasDerivAt (fun t => L (a₀ t)) (L (curvatureVariationEval ψ A a p v)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h₀
  exact h₁.unique (hL.congr_of_eventuallyEq (Filter.Eventually.of_forall he))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- Pointwise κ-pairing with an equivariant gauge coefficient. No Lie
group structure on the space of gauges or global integral asserted. -/
theorem pairedCurvatureVariation_horizontal_invariant
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    (∀ (p : M) (v : Fin 2 → E) (i : Fin 2),
      v i ∈ verticalSpace (E := E) (F := F) π p → κ (ξ p) (curvatureVariationEval ψ A a p v) = 0) ∧
    ∀ (g : G) (p : M) (v : Fin 2 → E),
      let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
      κ (ξ (ψ.action g p)) (curvatureVariationEval ψ A a (ψ.action g p) (fun i => dg (v i))) =
      κ (ξ p) (curvatureVariationEval ψ A a p v) := by
  refine ⟨?_,?_⟩
  · intro p v i hv
    rw [curvatureVariationEval_horizontal ψ π hπ A a p v i hv, map_zero]
  · intro g p v
    dsimp only
    rw [hξ, curvatureVariationEval_equivariant]
    exact hκ g _ _

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hasDerivAt_pairedCurvatureVariation
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D) (p : M) (v : Fin 2 → E) :
    HasDerivAt (fun t : ℝ => κ (ξ p)
      (curvatureMap ψ (curvatureConnectionLine ψ A a t) p v))
      (κ (ξ p) (curvatureVariationEval ψ A a p v)) 0 :=
  (κ (ξ p)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_curvatureVariationEval ψ A a p v)

#print axioms hasDerivAt_pairedCurvatureVariation
#print axioms curvatureVariationEval_horizontal
#print axioms curvatureVariationEval_equivariant
#print axioms pairedCurvatureVariation_horizontal_invariant
end CannasHarness.Smooth.Ch25Curvature
