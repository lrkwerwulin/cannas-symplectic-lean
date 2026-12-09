import CannasHarness.CodexAIGCUnnumbered25FlatModuli

/-! §25.4, PDF167 b003: curvature lands in the genuine horizontal
Ad-equivariant alternating two-forms. Chart smoothness is not bundled. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth.Ch25Curvature

open Ch25ConnectionAffine Ch25GaugeAction

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Each element of the structure group acts by its actual smooth diffeomorphism. -/
def actionDiffeomorph (ψ : SmoothAction D G E M) (g : G) :
    M ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M where
  toEquiv :=
    { toFun := ψ.action g, invFun := ψ.action g⁻¹
      left_inv := fun p => by rw [← ψ.mul, inv_mul_cancel, ψ.one]
      right_inv := fun p => by rw [← ψ.mul, mul_inv_cancel, ψ.one] }
  contMDiff_toFun := action_map_contMDiff ψ g
  contMDiff_invFun := action_map_contMDiff ψ g⁻¹

/-- Ad itself is the real continuous derivative of conjugation. -/
def adjointCLM (g : G) : D →L[ℝ] D :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (fun h : G => g * h * g⁻¹) 1

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem action_derivative_fundamental (ψ : SmoothAction D G E M) (g : G)
    (p : M) (X : D) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p (ψ.fundamental X p) =
      ψ.fundamental (adjointCLM (D := D) g X) (ψ.action g p) := by
  let a := ψ.action g
  let op : G → M := fun h => ψ.action h p
  let og : G → M := fun h => ψ.action h (a p)
  let cg : G → G := fun h => g * h * g⁻¹
  have hpc : op 1 = p := ψ.one p
  have hgc : cg 1 = 1 := by simp [cg]
  have hcg : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ cg :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have heq : a ∘ op = og ∘ cg := by
    funext h
    change ψ.action g (ψ.action h p) = ψ.action (g * h * g⁻¹) (ψ.action g p)
    rw [← ψ.mul, ← ψ.mul]
    simp [mul_assoc]
  have hh := mfderiv_congr (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,E)) (x := (1 : G)) heq
  have ha : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a := action_map_contMDiff ψ g
  have hop : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ op := orbit_map_contMDiff ψ p
  have hog : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ og := orbit_map_contMDiff ψ (a p)
  rw [mfderiv_comp 1 (ha.mdifferentiableAt (by simp)) (hop.mdifferentiableAt (by simp)),
      mfderiv_comp 1 (hog.mdifferentiableAt (by simp)) (hcg.mdifferentiableAt (by simp)),
      hpc,hgc] at hh
  exact congrArg (fun L : D →L[ℝ] E => L X) hh

/-- Exterior derivative commutes with a constant real continuous linear map
on the coefficients, including derivatives in chart domains. -/
theorem extDerivWithin_postcompose (L : D →L[ℝ] D) {s : Set E} {x : E}
    {a : E → E [⋀^Fin 1]→L[ℝ] D} (ha : DifferentiableWithinAt ℝ a s x)
    (hs : UniqueDiffWithinAt ℝ s x) :
    extDerivWithin (fun y => L.compContinuousAlternatingMap (a y)) s x =
      L.compContinuousAlternatingMap (extDerivWithin a s x) := by
  let LL : (E [⋀^Fin 1]→L[ℝ] D) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] D) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E D D (Fin 1) L
  have hla : DifferentiableWithinAt ℝ (fun y => L.compContinuousAlternatingMap (a y)) s x :=
    LL.differentiableAt.differentiableWithinAt.comp x ha (mapsTo_univ _ _)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDerivWithin_apply hla hs]
  change _ = L (extDerivWithin a s x v)
  rw [extDerivWithin_apply ha hs, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  have hiDiff : DifferentiableWithinAt ℝ (fun y => a y (i.removeNth v)) s x :=
    ha.continuousAlternatingMap_apply_const (i.removeNth v)
  rw [show (fun y => (L.compContinuousAlternatingMap (a y)) (i.removeNth v)) =
      (L ∘ fun y => a y (i.removeNth v)) from rfl,
    (L.hasFDerivAt.comp_hasFDerivWithinAt x hiDiff.hasFDerivWithinAt).fderivWithin hs]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Commute differentiation through a constant coefficient endomorphism. -/
theorem exteriorDerivative_postcompose (L : D →L[ℝ] D) (A : LieValuedOneForm E M D)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (LieValuedOneForm.inChart A p) (chartAt E p).target)
    (p : M) :
    exteriorDerivative (fun q => L.comp (A q)) p =
      L.compContinuousAlternatingMap (exteriorDerivative A p) := by
  let e := chartAt E p
  let a (y : E) := ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (A.inChart p y)
  have hy : e p ∈ e.target := e.map_source (mem_chart_source E p)
  let L₁ := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := D) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := (hA p (e p) hy).differentiableWithinAt (by simp)
  have ha : DifferentiableWithinAt ℝ a e.target (e p) := L₁.differentiableAt.differentiableWithinAt.comp _ h₁ (mapsTo_univ _ _)
  have hs := e.open_target.uniqueDiffOn (𝕜 := ℝ) _ hy
  have heq : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
        (LieValuedOneForm.inChart (fun q => L.comp (A q)) p y)) =
      (fun y => L.compContinuousAlternatingMap (a y)) := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  unfold exteriorDerivative
  dsimp only
  rw [heq, extDerivWithin_postcompose L ha hs]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem connection_pullback_action (ψ : SmoothAction D G E M) (g : G)
    (A : ConnectionForms ψ) :
    pullback (actionDiffeomorph ψ g) A.1 = fun p => (adjointCLM (D := D) g).comp (A.1 p) := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  exact A.2.equivariant g p v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem action_transport_horizontal (ψ : SmoothAction D G E M) (g : G)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    let da : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    da (horizontalProjection ψ A.1 p v) =
      horizontalProjection ψ A.1 (ψ.action g p) (da v) := by
  let da : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  change da (horizontalProjection ψ A.1 p v) =
    horizontalProjection ψ A.1 (ψ.action g p) (da v)
  rw [horizontalProjection_apply, horizontalProjection_apply, da.map_sub]
  apply congrArg (fun w : E => da v - w)
  have he : (A.1 (ψ.action g p)) (da v) = adjointCLM (D := D) g (A.1 p v) :=
    A.2.equivariant g p v
  have ha : da (ψ.fundamental (A.1 p v) p) =
      ψ.fundamental (adjointCLM (D := D) g (A.1 p v)) (ψ.action g p) :=
    action_derivative_fundamental ψ g p (A.1 p v)
  rw [he]
  exact ha

/-- The actual curvature is Ad-equivariant for the structure group, not merely
natural under gauge bundle automorphisms. -/
theorem curvature_structure_equivariant (ψ : SmoothAction D G E M) (g : G)
    (A : ConnectionForms ψ) (p : M) :
    let da : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    (curvature ψ A.1 (ψ.action g p)).compContinuousLinearMap da =
      (adjointCLM (D := D) g).compContinuousAlternatingMap (curvature ψ A.1 p) := by
  let da : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  let Ad := adjointCLM (D := D) g
  have hn := exteriorDerivative_pullback (actionDiffeomorph ψ g) A.1 A.2.smooth p
  rw [connection_pullback_action ψ g A, exteriorDerivative_postcompose Ad A.1 A.2.smooth p] at hn
  have hd : (exteriorDerivative A.1 (ψ.action g p)).compContinuousLinearMap da =
      Ad.compContinuousAlternatingMap (exteriorDerivative A.1 p) := hn.symm
  apply ContinuousAlternatingMap.ext
  intro v
  let H := horizontalProjection ψ A.1 p
  change (exteriorDerivative A.1 (ψ.action g p))
    (fun i => horizontalProjection ψ A.1 (ψ.action g p) (da (v i))) =
    Ad (exteriorDerivative A.1 p (fun i => H (v i)))
  have hh : (fun i => horizontalProjection ψ A.1 (ψ.action g p) (da (v i))) =
      (fun i => da (H (v i))) := by
    funext i
    exact (action_transport_horizontal ψ g A p (v i)).symm
  rw [hh]
  exact congrArg (fun L : E [⋀^Fin 2]→L[ℝ] D => L (fun i => H (v i))) hd

variable {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B]

/-- Native horizontal Ad-equivariant alternating two-forms. Smoothness is
not bundled here; it is a separate geometric property. -/
def IsHorizontalAdEquivariant (ψ : SmoothAction D G E M) (π : M → B)
    (beta : LieValuedForm (D := D) (E := E) (M := M) 2) : Prop :=
  (∀ (p : M) (v : Fin 2 → E) (i : Fin 2), v i ∈ verticalSpace (F := F) π p → beta p v = 0) ∧
  (∀ (g : G) (p : M),
    let da : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    (beta (ψ.action g p)).compContinuousLinearMap da =
      (adjointCLM (D := D) g).compContinuousAlternatingMap (beta p))

/-- Literal curvature, with native horizontal and Ad-equivariant codomain.
No Hamiltonian-moment assertion is made. -/
def curvatureMapInvariant (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (A : ConnectionForms ψ) :
    {beta : LieValuedForm (D := D) (E := E) (M := M) 2 //
      IsHorizontalAdEquivariant (F := F) ψ π beta} :=
  ⟨curvatureMap ψ A, by
    constructor
    · intro p v i hv
      have hv' : v i ∈ Set.range (fun X : D => ψ.fundamental X p) :=
        (fundamental_image_eq_vertical ψ π hπ p).symm ▸ hv
      obtain ⟨X,hX⟩ := hv'
      change exteriorDerivative A.1 p (fun j => horizontalProjection ψ A.1 p (v j)) = 0
      apply (exteriorDerivative A.1 p).map_coord_zero i
      change horizontalProjection ψ A.1 p (v i) = 0
      rw [← hX, horizontalProjection_fundamental]
    · intro g p
      exact curvature_structure_equivariant ψ g A p⟩

#print axioms actionDiffeomorph
#print axioms adjointCLM
#print axioms action_derivative_fundamental
#print axioms extDerivWithin_postcompose
#print axioms exteriorDerivative_postcompose
#print axioms connection_pullback_action
#print axioms action_transport_horizontal
#print axioms curvature_structure_equivariant
#print axioms IsHorizontalAdEquivariant
#print axioms curvatureMapInvariant

end CannasHarness.Smooth.Ch25Curvature
