import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-! Cannas da Silva §21.5, exercise on printed page 130 (PDF page 138, b008).
Left invariance is the actual derivative-of-translation identity on a section,
not a parametrization by its value at the identity. Smoothness follows from
this identity, by differentiating multiplication in the second variable. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function
namespace CannasHarness.Smooth.Ch21Left

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H)

variable (G) in
/-- Arbitrary sections fixed by all left translations. -/
def leftFields : Submodule ℝ ((x : G) → TangentSpace I x) where
  carrier := {X | ∀ g x : G, mfderiv I I (g * ·) x (X x) = X (g*x)}
  zero_mem' := by intro g x; exact map_zero _
  add_mem' := by
    intro X Y hX hY g x
    exact (map_add _ (X x) (Y x)).trans (congrArg₂ (· + ·) (hX g x) (hY g x))
  smul_mem' := by
    intro c X hX g x
    exact (map_smul _ c (X x)).trans (congrArg (c • ·) (hX g x))

variable [LieGroup I ∞ G]

/-- Transport along a product is the composite of the two transports. -/
theorem left_extension_invariant (v : TangentSpace I (1 : G)) :
    mulInvariantVectorField v ∈ leftFields G I := by
  intro g x
  have he : (fun a => (g*x)*a) = (fun a => g*a) ∘ (fun a => x*a) := by
    funext a; exact mul_assoc g x a
  have hm (a b : G) : MDifferentiableAt I I (a * ·) b :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  unfold mulInvariantVectorField
  rw [he, mfderiv_comp (I' := I) _ (hm g _) (hm x _)]
  let D : G → E →L[ℝ] E := fun y => mfderiv I I (g * ·) y
  let w : E := mfderiv I I (x * ·) 1 v
  exact congrArg (fun y => D y w) (mul_one x).symm

omit [LieGroup I ∞ G] in
theorem left_extension_at_one (v : TangentSpace I (1 : G)) :
    mulInvariantVectorField v 1 = v := by
  have he : ((1 : G) * ·) = id := funext one_mul
  unfold mulInvariantVectorField
  rw [he, mfderiv_id]
  rfl

omit [LieGroup I ∞ G] in
theorem left_reconstruction (X : leftFields G I) :
    mulInvariantVectorField (X.val 1) = X.val := by
  funext g
  have h := X.property g 1
  let F : G → E := X.val
  exact h.trans (congrArg F (mul_one g))

/-- Smoothness into the true tangent bundle; in particular no smoothness of
an arbitrary input section is needed to deduce smoothness from invariance. -/
theorem left_extension_smooth (v : TangentSpace I (1 : G)) :
    ContMDiff I I.tangent ∞ (fun g : G => (mulInvariantVectorField v g : TangentBundle I G)) := by
  let input (g : G) : TangentBundle I G × TangentBundle I G :=
    (TotalSpace.mk' E g 0, TotalSpace.mk' E 1 v)
  have hi : ContMDiff I (I.tangent.prod I.tangent) ∞ input :=
    (contMDiff_zeroSection ℝ (TangentSpace I : G → Type _)).prodMk contMDiff_const
  have hp := (contMDiff_mul (G := G) I ∞).contMDiff_tangentMap (m := ∞) (by simp)
  have hs := hp.comp (contMDiff_equivTangentBundleProd_symm.comp hi)
  convert! hs with g
  · simp [input]
  · simp only [comp_apply, tangentMap, input]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    simp +instances [mulInvariantVectorField]
    rfl

theorem left_fields_iff (X : (x : G) → TangentSpace I x) :
    X ∈ leftFields G I ↔
      ContMDiff I I.tangent ∞ (fun g : G => (X g : TangentBundle I G)) ∧
      ∀ g x : G, mfderiv I I (g * ·) x (X x) = X (g*x) := by
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hs := left_extension_smooth I (X 1)
  rw [left_reconstruction I ⟨X, h⟩] at hs
  exact hs

variable (G) in
/-- The requested linear equivalence, with evaluation as its actual forward map. -/
def left_eval_equiv : leftFields G I ≃ₗ[ℝ] TangentSpace I (1 : G) where
  toFun X := X.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨mulInvariantVectorField v, left_extension_invariant I v⟩
  left_inv X := Subtype.ext (left_reconstruction I X)
  right_inv v := left_extension_at_one I v

/-- Literal theorem exposing the forward and inverse formulas. -/
theorem actual_left_invariant_eval :
    ∃ e : leftFields G I ≃ₗ[ℝ] TangentSpace I (1 : G),
      (∀ X, e X = X.val 1) ∧
      (∀ v g, (e.symm v).val g = mfderiv I I (g * ·) 1 v) :=
  ⟨left_eval_equiv G I, fun _ => rfl, fun _ _ => rfl⟩

/-- Native bracket of the two vector fields, at every point of the group. -/
theorem left_bracket_transport [CompleteSpace E] (X Y : leftFields G I) :
    VectorField.mlieBracket I X.val Y.val =
      ((left_eval_equiv G I).symm ⁅X.val 1, Y.val 1⁆).val := by
  letI : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  change _ = mulInvariantVectorField ⁅X.val 1, Y.val 1⁆
  rw [GroupLieAlgebra.bracket_def, mulInvariantVector_mlieBracket,
    left_reconstruction I X, left_reconstruction I Y]

#print axioms left_extension_invariant
#print axioms left_extension_smooth
#print axioms left_fields_iff
#print axioms actual_left_invariant_eval
#print axioms left_bracket_transport
end CannasHarness.Smooth.Ch21Left
