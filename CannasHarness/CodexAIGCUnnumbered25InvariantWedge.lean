import CannasHarness.CodexAIGCUnnumbered25CurvatureMap
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! Cannas da Silva §25.3, physical p.166 b007–009.
The first (form-valued) arrow of the Atiyah–Bott pairing. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch25InvariantWedge

open Ch25ConnectionAffine

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

/-- Ad-invariance of the actual continuous bilinear pairing. Positivity is
not built in: a noncompact semisimple group's Killing form may be indefinite. -/
def IsAdInvariant (κ : D →L[ℝ] D →L[ℝ] ℝ) : Prop :=
  ∀ (g : G) (x y : D), κ (adjointAtOne (D := D) g x)
    (adjointAtOne (D := D) g y) = κ x y

/-- The intrinsic contraction of the two Lie-valued one-forms with κ,
alternated without a factor of one-half. -/
def pairedWedge (κ : D →L[ℝ] D →L[ℝ] ℝ) (a b : LieValuedOneForm E M D) :
    Form E M 2 := fun p =>
  let ap : E →L[ℝ] D := a p
  let bp : E →L[ℝ] D := b p
  let evalB : (D →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ E D ℝ).flip bp)
  let out : E [⋀^Fin 2]→L[ℝ] ℝ := ContinuousAlternatingMap.alternatizeUncurryFin (evalB.comp (κ.comp ap))
  out

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The paired wedge has exactly the coordinate-free evaluation of b008. -/
theorem pairedWedge_eval (κ : D →L[ℝ] D →L[ℝ] ℝ) (a b : LieValuedOneForm E M D)
    (p : M) (u v : E) :
    Form.eval₂ (pairedWedge κ a b) p u v =
      κ (a p u) (b p v) - κ (a p v) (b p u) := by
  let ap : E →L[ℝ] D := a p
  let bp : E →L[ℝ] D := b p
  let evalB : (D →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.compL ℝ E D ℝ).flip bp)
  change ContinuousAlternatingMap.alternatizeUncurryFin (evalB.comp (κ.comp ap)) ![u,v] =
    κ (ap u) (bp v) - κ (ap v) (bp u)
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hv : Fin.removeNth 0 (![u,v] : Fin 2 → E) = ![v] := by
    funext i; fin_cases i; rfl
  have hu : Fin.removeNth 1 (![u,v] : Fin 2 → E) = ![u] := by
    funext i; fin_cases i; rfl
  rw [hv, hu]
  change (-1 : ℤ) ^ (Fin.val (0 : Fin 2)) • κ (ap u) (bp v) +
    (-1 : ℤ) ^ (Fin.val (1 : Fin 2)) • κ (ap v) (bp u) =
    κ (ap u) (bp v) - κ (ap v) (bp u)
  simp [sub_eq_add_neg]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
/-- The formula annihilates the vertical tangent directions. -/
theorem pairedWedge_horizontal (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (a b : differenceForms ψ) (p : M) (u v : E)
    (hu : u ∈ verticalSpace (F := F) π p) :
    Form.eval₂ (pairedWedge κ a.1 b.1) p u v = 0 := by
  have hu' : u ∈ Set.range (fun X : D => ψ.fundamental X p) :=
    (fundamental_image_eq_vertical ψ π hπ p).symm ▸ hu
  obtain ⟨X, rfl⟩ := hu'
  rw [pairedWedge_eval, a.2.horizontal, b.2.horizontal]
  simp

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Ad-invariance of the pairing is exactly what makes the scalar wedge invariant. -/
theorem pairedWedge_invariant (ψ : SmoothAction D G E M)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (a b : differenceForms ψ) (g : G) :
    Form.pullback (E := E) (ψ.action g) (pairedWedge κ a.1 b.1) =
      pairedWedge κ a.1 b.1 := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w = ![w 0, w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  have hv : (fun i : Fin 2 => dg (![w 0, w 1] i)) = ![dg (w 0), dg (w 1)] := by
    funext i
    fin_cases i <;> rfl
  change (pairedWedge κ a.1 b.1 (ψ.action g p)) (fun i => dg (![w 0, w 1] i)) = _
  rw [hv]
  change Form.eval₂ (pairedWedge κ a.1 b.1) (ψ.action g p) (dg (w 0)) (dg (w 1)) =
    Form.eval₂ (pairedWedge κ a.1 b.1) p (w 0) (w 1)
  rw [pairedWedge_eval, pairedWedge_eval]
  have ha (x : E) : a.1 (ψ.action g p) (dg x) = adjointAtOne (D := D) g (a.1 p x) :=
    a.2.equivariant g p x
  have hb (x : E) : b.1 (ψ.action g p) (dg x) = adjointAtOne (D := D) g (b.1 p x) :=
    b.2.equivariant g p x
  rw [ha, hb, ha, hb, hκ, hκ]

/-- The actual smooth scalar basic two-forms on the total space:
horizontal for the principal projection and invariant under the group. -/
def IsBasicTwoForm (ψ : SmoothAction D G E M) (π : M → B) (η : Form E M 2) : Prop :=
  η.IsSmooth ∧ (∀ (p : M) (u v : E), u ∈ verticalSpace (F := F) π p →
    Form.eval₂ η p u v = 0) ∧
    ∀ g : G, Form.pullback (E := E) (ψ.action g) η = η

/-- The literal pullback-bijection assertion of b009, expressed as existence
and uniqueness of smooth preimages and characterization by basicness. -/
def basicTwoForm_iff_uniqueDescendedStatement (ψ : SmoothAction D G E M) (π : M → B) :
    Prop :=
  IsPrincipalBundle (F := F) ψ π →
    ∀ η : Form E M 2, IsBasicTwoForm (F := F) ψ π η ↔
      ∃! β : Form F B 2, β.IsSmooth ∧ Form.pullback (E := E) π β = η

/-- For actual affine differences, the paired wedge is the pullback of
a unique smooth form on the base. This is the first arrow in b008,
not the integration or weak nondegeneracy assertion. -/
def pairedWedge_uniqueDescendedStatement (ψ : SmoothAction D G E M) (π : M → B)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) : Prop :=
  IsPrincipalBundle (F := F) ψ π → IsAdInvariant (G := G) κ →
    ∀ a b : differenceForms ψ,
      ∃! β : Form F B 2, β.IsSmooth ∧ Form.pullback (E := E) π β = pairedWedge κ a.1 b.1

end CannasHarness.Smooth.Ch25InvariantWedge

#print axioms CannasHarness.Smooth.Ch25InvariantWedge.pairedWedge
#print axioms CannasHarness.Smooth.Ch25InvariantWedge.pairedWedge_eval
#print axioms CannasHarness.Smooth.Ch25InvariantWedge.pairedWedge_horizontal
#print axioms CannasHarness.Smooth.Ch25InvariantWedge.pairedWedge_invariant
#print axioms CannasHarness.Smooth.Ch25InvariantWedge.basicTwoForm_iff_uniqueDescendedStatement
#print axioms CannasHarness.Smooth.Ch25InvariantWedge.pairedWedge_uniqueDescendedStatement
