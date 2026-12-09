import CannasHarness.CodexAIGCChapter25RightTranslationChart

/-! §25.2, physical PDF165:b005(a): the literal structure constants and
the half-sum of evaluated wedges for the vertical part of dA. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [Fintype ι]

/-- The i-th coordinate of the actual bracket of two basis vectors. -/
def connectionStructureConstant (b : Module.Basis ι ℝ D) (i l m : ι) : ℝ :=
  b.repr (lieBracketAtUnit (G := G) (b l) (b m)) i

theorem lieBracketAtUnit_basis_expansion (b : Module.Basis ι ℝ D) (X Y : D) :
    lieBracketAtUnit (G := G) X Y =
      ∑ l, ∑ m, (b.repr X l * b.repr Y m) • lieBracketAtUnit (G := G) (b l) (b m) := by
  let L : D →L[ℝ] D →L[ℝ] D := connectionAdjointDifferential (G := G)
  simp_rw [← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G)]
  change L X Y = ∑ l, ∑ m, (b.repr X l * b.repr Y m) • L (b l) (b m)
  calc
    L X Y = L (∑ l, b.repr X l • b l) (∑ m, b.repr Y m • b m) := by rw [b.sum_repr,b.sum_repr]
    _ = ∑ l, ∑ m, (b.repr X l * b.repr Y m) • L (b l) (b m) := by
      let y : D := ∑ m, b.repr Y m • b m
      let ev := ContinuousLinearMap.apply ℝ D y
      change (ev.comp L) (∑ l, b.repr X l • b l) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_smul]
      change b.repr X l • L (b l) y = _
      dsimp only [y]
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [map_smul,smul_smul]

theorem lieBracketAtUnit_basis_wedge_expansion (b : Module.Basis ι ℝ D) (X Y : D) :
    lieBracketAtUnit (G := G) X Y =
      (1/2 : ℝ) • ∑ l, ∑ m, ∑ i,
        ((b.repr X l * b.repr Y m - b.repr Y l * b.repr X m) *
          connectionStructureConstant (G := G) b i l m) • b i := by
  let B : D → D → D := lieBracketAtUnit (G := G)
  let C := connectionStructureConstant (G := G) b
  have hrow (l m : ι) : (∑ i, C i l m • b i) = B (b l) (b m) :=
    b.sum_repr _
  have hsum : (∑ l, ∑ m, ∑ i,
      ((b.repr X l * b.repr Y m - b.repr Y l * b.repr X m) * C i l m) • b i) =
    ∑ l, ∑ m, (b.repr X l * b.repr Y m - b.repr Y l * b.repr X m) • B (b l) (b m) := by
    simp_rw [← smul_smul, ← Finset.smul_sum, hrow]
  have hskew : B Y X = - B X Y :=
    VectorField.mlieBracket_swap_apply
  change B X Y = (1/2 : ℝ) • ∑ l, ∑ m, ∑ i,
    ((b.repr X l * b.repr Y m - b.repr Y l * b.repr X m) * C i l m) • b i
  rw [hsum]
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  change B X Y = (1/2 : ℝ) •
    ((∑ l, ∑ m, (b.repr X l * b.repr Y m) • B (b l) (b m)) -
     (∑ l, ∑ m, (b.repr Y l * b.repr X m) • B (b l) (b m)))
  rw [← lieBracketAtUnit_basis_expansion (G := G) b X Y,
    ← lieBracketAtUnit_basis_expansion (G := G) b Y X]
  change B X Y = (1/2 : ℝ) • (B X Y - B Y X)
  rw [hskew,sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- Evaluated wedge of the two actual scalar coefficient one-forms
A_l and A_m; its order is A_l(u) A_m(v) − A_l(v) A_m(u). -/
def connectionCoordinateWedgeEval (b : Module.Basis ι ℝ D)
    (A : LieValuedOneForm E M D) (p : M) (l m : ι) (u v : E) : ℝ :=
  b.repr (A p u) l * b.repr (A p v) m -
    b.repr (A p v) l * b.repr (A p u) m

theorem connection_exteriorDerivative_vertical_structureConstants
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (b : Module.Basis ι ℝ D) (p : M) (u v : E) :
    ((exteriorDerivative A.1 p).compContinuousLinearMap (connectionVerticalProjection ψ A p))
      ![u,v] = (1/2 : ℝ) • ∑ l, ∑ m, ∑ i,
        (connectionCoordinateWedgeEval b A.1 p l m u v *
          connectionStructureConstant (G := G) b i l m) • b i := by
  let V := connectionVerticalProjection ψ A p
  have hvec : (fun i => V (![u,v] (i : Fin 2))) =
      ![ψ.fundamental (A.1 p u) p, ψ.fundamental (A.1 p v) p] := by
    funext i
    fin_cases i <;> rfl
  change (exteriorDerivative A.1 p) (fun i => V (![u,v] i)) = _
  rw [hvec]
  refine (exteriorDerivative_fundamental_pair_eq_lieBracketAtUnit ψ A p (A.1 p u) (A.1 p v)).trans ?_
  exact lieBracketAtUnit_basis_wedge_expansion (G := G) b (A.1 p u) (A.1 p v)

#print axioms lieBracketAtUnit_basis_expansion
#print axioms lieBracketAtUnit_basis_wedge_expansion
#print axioms connection_exteriorDerivative_vertical_structureConstants
theorem connection_mixedExteriorDerivative_zero
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) :
    connectionTwoFormMixed ψ A p (exteriorDerivative A.1 p) = 0 := by
  let B := exteriorDerivative A.1 p
  let H := horizontalProjection ψ A.1 p
  let V := connectionVerticalProjection ψ A p
  ext w
  have hw : (![w 0,w 1] : Fin 2 → E) = w := by funext i; fin_cases i <;> rfl
  rw [← hw]
  have hh (u : E) : A.1 p (H u) = 0 :=
    DFunLike.congr_fun (connectionForm_comp_horizontal_eq_zero ψ A p) u
  have h₁ : B ![V (w 0),H (w 1)] = 0 :=
    exteriorDerivative_fundamental_horizontal_zero ψ A p _ _ (hh (w 1))
  have h₂ : B ![H (w 0),V (w 1)] = 0 :=
    exteriorDerivative_horizontal_fundamental_zero ψ A p _ _ (hh (w 0))
  rw [connection_twoForm_mixed_eval, h₁, h₂, add_zero]
  rfl

theorem connection_exteriorDerivative_eq_vertical_add_curvature
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) :
    exteriorDerivative A.1 p =
      (exteriorDerivative A.1 p).compContinuousLinearMap (connectionVerticalProjection ψ A p) +
        curvature ψ A.1 p := by
  have h := connection_twoForm_split ψ A p (exteriorDerivative A.1 p)
  rw [connection_mixedExteriorDerivative_zero, add_zero] at h
  exact h

theorem connection_exteriorDerivative_structureConstants_add_curvature
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ)
    (b : Module.Basis ι ℝ D) (p : M) (u v : E) :
    exteriorDerivative A.1 p ![u,v] =
      (1/2 : ℝ) • (∑ l, ∑ m, ∑ i,
        (connectionCoordinateWedgeEval b A.1 p l m u v *
          connectionStructureConstant (G := G) b i l m) • b i) + curvature ψ A.1 p ![u,v] := by
  let B := exteriorDerivative A.1 p
  let V := connectionVerticalProjection ψ A p
  have hs : B ![u,v] = B.compContinuousLinearMap V ![u,v] + curvature ψ A.1 p ![u,v] :=
    DFunLike.congr_fun (connection_exteriorDerivative_eq_vertical_add_curvature ψ A p) ![u,v]
  rw [hs]
  congr 1
  exact connection_exteriorDerivative_vertical_structureConstants ψ A b p u v

#print axioms connection_mixedExteriorDerivative_zero
#print axioms connection_exteriorDerivative_eq_vertical_add_curvature
#print axioms connection_exteriorDerivative_structureConstants_add_curvature
end CannasHarness.Smooth.Ch25Curvature
