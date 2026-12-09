import CannasHarness.CodexAIGCUnnumbered25ConnectionVertical

/-! §25.4, PDF 167 b003 and b005: literal two-form curvature, horizontal
values, and the level-zero connection space. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch25Curvature

open Ch25ConnectionAffine

variable {D G E M B F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]

/-- The actual Lie-algebra-valued covariant alternating tensors. -/
abbrev LieValuedForm (k : ℕ) :=
  M → E [⋀^Fin k]→L[ℝ] D

/-- The tangent-to-orbit derivative, bundled as a real linear map. -/
def fundamentalCLM (ψ : SmoothAction D G E M) (p : M) : D →L[ℝ] E :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G => ψ.action g p) 1

/-- Horizontal part `v - (A(v))♯` in the book's actual curvature definition. -/
def horizontalProjection (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D)
    (p : M) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (fundamentalCLM ψ p).comp (show E →L[ℝ] D from A p)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem horizontalProjection_apply (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D)
    (p : M) (v : E) :
    horizontalProjection ψ A p v = v - (show E from ψ.fundamental (A p v) p) := rfl

/-- Exterior derivative of a Lie-algebra-valued one-form, using its local
representative and transporting the resulting two-form to the tangent space. -/
def exteriorDerivative (A : LieValuedOneForm E M D) :
    LieValuedForm (E := E) (M := M) (D := D) 2 := fun p =>
  let e := chartAt E p
  let coord := fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
    (LieValuedOneForm.inChart A p y)
  let de := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  (extDerivWithin coord e.target (e p)).compContinuousLinearMap de

/-- The native curvature as a continuous alternating two-form, obtained by
feeding both horizontal components into the exterior derivative. -/
def curvature (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D) :
    LieValuedForm (E := E) (M := M) (D := D) 2 :=
  fun p => (exteriorDerivative A p).compContinuousLinearMap (horizontalProjection ψ A p)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- This bundled map literally agrees with numbered Definition 25.4. -/
theorem curvature_apply (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D)
    (p : M) (u v : E) :
    curvature ψ A p ![u,v] = connectionCurvature ψ A p u v := by
  let e := chartAt E p
  let coord := fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
    (LieValuedOneForm.inChart A p y)
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  change extDerivWithin coord e.target (e p)
      (fun i => de (horizontalProjection ψ A p (![u,v] i))) =
    extDerivWithin coord e.target (e p)
      ![de (u - (show E from ψ.fundamental (A p u) p)), de (v - (show E from ψ.fundamental (A p v) p))]
  apply congrArg (fun args => extDerivWithin coord e.target (e p) args)
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem horizontalProjection_fundamental (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (p : M) (X : D) : horizontalProjection ψ A.1 p (ψ.fundamental X p) = 0 := by
  rw [horizontalProjection_apply, A.2.vertical, sub_self]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem curvature_zero_first_vertical (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (A : ConnectionForms ψ) (p : M) {u v : E}
    (hu : u ∈ verticalSpace (F := F) π p) : curvature ψ A.1 p ![u,v] = 0 := by
  have hu' : u ∈ Set.range (fun X : D => ψ.fundamental X p) :=
    (fundamental_image_eq_vertical ψ π hπ p).symm ▸ hu
  obtain ⟨X,rfl⟩ := hu'
  unfold curvature
  change exteriorDerivative A.1 p (fun i => horizontalProjection ψ A.1 p (![ψ.fundamental X p,v] i)) = 0
  exact (exteriorDerivative A.1 p).map_coord_zero 0 (show horizontalProjection ψ A.1 p (![ψ.fundamental X p,v] (0 : Fin 2)) = 0 from
    horizontalProjection_fundamental ψ A p X)

/-- Curvature, as a map on the bundled space of genuine smooth connections. -/
def curvatureMap (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) :
    LieValuedForm (E := E) (M := M) (D := D) 2 := curvature ψ A.1

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem curvatureMap_eq_zero_iff (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) :
    curvatureMap ψ A = 0 ↔ IsFlatConnection ψ A.1 := by
  constructor
  · intro h
    refine ⟨A.2, fun p u v => ?_⟩
    rw [← curvature_apply]
    exact congrArg (fun (beta : LieValuedForm (E := E) (M := M) (D := D) 2) => beta p ![u,v]) h
  · intro h
    funext p
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by
      funext i; fin_cases i <;> rfl
    rw [hw]
    exact (curvature_apply ψ A.1 p (w 0) (w 1)).trans (h.2 p (w 0) (w 1))

/-- The true zero level of the curvature map; the quotient is constructed
only once genuine preservation by gauge transformations is verified. -/
abbrev FlatLevel (ψ : SmoothAction D G E M) :=
  {A : ConnectionForms ψ // curvatureMap ψ A = 0}

#print axioms horizontalProjection
#print axioms exteriorDerivative
#print axioms curvature
#print axioms curvature_apply
#print axioms curvature_zero_first_vertical
#print axioms curvatureMap_eq_zero_iff
#print axioms FlatLevel

end CannasHarness.Smooth.Ch25Curvature
