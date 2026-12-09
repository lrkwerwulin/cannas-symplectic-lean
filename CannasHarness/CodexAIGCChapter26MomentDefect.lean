import CannasHarness.CodexAIGCChapter26ManifoldRelatedBracket
import CannasHarness.CodexAIGCChapter26HamiltonianLieHom
import CannasHarness.CodexAIGCChapter26CELowSquare

/-! §26.3 PDF174:b003: the actual Poisson defect has zero differential,
and its evaluation is a genuine Lie algebra two-cocycle. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26MomentExistence
open Ch26HamiltonianExact

section Algebra
variable {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing A] [LieAlgebra ℝ A]

private def defect (τ : L →ₗ[ℝ] A) (x y : L) : A :=
  τ ⁅x,y⁆ - ⁅τ x,τ y⁆

private theorem cyclic_left {B : Type*} [LieRing B] (a b c : B) :
    ⁅⁅a,b⁆,c⁆ + ⁅⁅b,c⁆,a⁆ + ⁅⁅c,a⁆,b⁆ = 0 := by
  have h := lie_jacobi a b c
  rw [← lie_skew ⁅a,b⁆ c, ← lie_skew ⁅b,c⁆ a, ← lie_skew ⁅c,a⁆ b]
  rw [← neg_add, ← neg_add]
  rw [show ⁅c,⁅a,b⁆⁆ + ⁅a,⁅b,c⁆⁆ + ⁅b,⁅c,a⁆⁆ =
    ⁅a,⁅b,c⁆⁆ + ⁅b,⁅c,a⁆⁆ + ⁅c,⁅a,b⁆⁆ by abel, h, neg_zero]

/-- A central defect satisfies the cyclic identity, using both native
Jacobi identities and no cocycle premise. -/
theorem centralDefect_cyclic (τ : L →ₗ[ℝ] A)
    (hc : ∀ x y z, ⁅defect τ x y, τ z⁆ = 0) (x y z : L) :
    defect τ ⁅x,y⁆ z + defect τ ⁅y,z⁆ x + defect τ ⁅z,x⁆ y = 0 := by
  have h (a b c : L) : ⁅τ ⁅a,b⁆,τ c⁆ = ⁅⁅τ a,τ b⁆,τ c⁆ := by
    apply sub_eq_zero.mp
    rw [← sub_lie]
    exact hc a b c
  simp only [defect,h]
  calc
    _ = τ (⁅⁅x,y⁆,z⁆ + ⁅⁅y,z⁆,x⁆ + ⁅⁅z,x⁆,y⁆) -
        (⁅⁅τ x,τ y⁆,τ z⁆ + ⁅⁅τ y,τ z⁆,τ x⁆ + ⁅⁅τ z,τ x⁆,τ y⁆) := by
      simp only [map_add]
      abel
    _ = 0 := by rw [cyclic_left x y z, cyclic_left (τ x) (τ y) (τ z), map_zero, sub_zero]
end Algebra

section Geometry
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "A" => C^∞⟮IE,M; 𝓘(ℝ,ℝ),ℝ⟯
local instance ch26DefectLieGroup3 : LieGroup ID (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := (∞ : WithTop ℕ∞)) (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)

private def asHam (f : A) : SmoothHamiltonians E M := ⟨f,f.contMDiff⟩

/-- The actual difference has zero differential on all components. -/
theorem liftedPoissonDefect_mfderiv_zero (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (τ : D →ₗ[ℝ] A)
    (hτ : ∀ X p, hamiltonianVector w (τ X) p = ψ.fundamental X p)
    (X Y : D) (p : M) :
    mfderiv IE 𝓘(ℝ,ℝ) (fun q => τ (lieBracketAtUnit (D := D) (G := G) X Y) q -
      poissonBracket w (τ X) (τ Y) q) p = 0 := by
  let a : A := τ (lieBracketAtUnit (D := D) (G := G) X Y)
  let b : A := ⟨poissonBracket w (τ X) (τ Y), ch26PoissonBracket_smooth w (asHam (τ X)) (asHam (τ Y))⟩
  have ha : hamiltonianVector w a p = hamiltonianVector w b p := by
    have hx : hamiltonianVector w (τ X) = ψ.fundamental X := funext (hτ X)
    have hy : hamiltonianVector w (τ Y) = ψ.fundamental Y := funext (hτ Y)
    change hamiltonianVector w a p = hamiltonianVector w (poissonBracket w (τ X) (τ Y)) p
    have hp := ch26HamiltonianVector_poisson_eq_neg_bracket w (asHam (τ X)) (asHam (τ Y)) p
    change hamiltonianVector w (poissonBracket w (τ X) (τ Y)) p = _ at hp
    rw [hp]
    change _ = -(VectorField.mlieBracket IE (hamiltonianVector w (τ X))
      (hamiltonianVector w (τ Y)) p : E)
    rw [hx,hy,fundamental_mlieBracket_eq_neg,neg_neg]
    exact hτ _ p
  have eqA := (ch26SmoothHamiltonianField_generates w (asHam a)).2 p
  have eqB := (ch26SmoothHamiltonianField_generates w (asHam b)).2 p
  have hXa : (ch26SmoothHamiltonianField w (asHam a)).atPoint p = hamiltonianVector w a p :=
    congrFun (ch26SmoothHamiltonianField_eq w (asHam a)) p
  have hXb : (ch26SmoothHamiltonianField w (asHam b)).atPoint p = hamiltonianVector w b p :=
    congrFun (ch26SmoothHamiltonianField_eq w (asHam b)) p
  have hd : mfderiv IE 𝓘(ℝ,ℝ) a p = mfderiv IE 𝓘(ℝ,ℝ) b p := by
    apply ContinuousLinearMap.ext
    intro v
    have hA : w.form.eval₂ p ((ch26SmoothHamiltonianField w (asHam a)).atPoint p) v =
        mfderiv IE 𝓘(ℝ,ℝ) a p v := eqA v
    have hB : w.form.eval₂ p ((ch26SmoothHamiltonianField w (asHam b)).atPoint p) v =
        mfderiv IE 𝓘(ℝ,ℝ) b p v := eqB v
    rw [hXa,ha] at hA
    rw [hXb] at hB
    exact hA.symm.trans hB
  change mfderiv IE 𝓘(ℝ,ℝ) ((a : M → ℝ) - (b : M → ℝ)) p = 0
  rw [mfderiv_sub (a.contMDiff.mdifferentiableAt (by simp)) (b.contMDiff.mdifferentiableAt (by simp)), hd,sub_self]

#print axioms liftedPoissonDefect_mfderiv_zero

theorem liftedPoissonDefect_locallyConstant (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (τ : D →ₗ[ℝ] A)
    (hτ : ∀ X p, hamiltonianVector w (τ X) p = ψ.fundamental X p) (X Y : D) :
    IsLocallyConstant (fun p => τ (lieBracketAtUnit (D := D) (G := G) X Y) p -
      poissonBracket w (τ X) (τ Y) p) := by
  let a : A := τ (lieBracketAtUnit (D := D) (G := G) X Y)
  let b : A := ⟨poissonBracket w (τ X) (τ Y), ch26PoissonBracket_smooth w (asHam (τ X)) (asHam (τ Y))⟩
  exact scalar_locallyConstant_of_zeroDifferential (asHam (a - b))
    (liftedPoissonDefect_mfderiv_zero ψ w τ hτ X Y)

#print axioms liftedPoissonDefect_locallyConstant


/-- Actual evaluation as a bilinear two-cochain. -/
def liftedPoissonDefectAt (w : SymplecticForm E M) (τ : D →ₗ[ℝ] A) (p : M) :
    LinearMap.BilinForm ℝ (GroupLieAlgebra ID G) := by
  let τ' : GroupLieAlgebra ID G →ₗ[ℝ] Ch26PoissonFunctions w := τ
  let ev : Ch26PoissonFunctions w →ₗ[ℝ] ℝ :=
    { toFun := fun f => f.toSmooth p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact
    { toFun := fun x =>
        { toFun := fun y => ev (defect τ' x y)
          map_add' := fun y z => by simp [defect, lie_add, sub_add_sub_comm]
          map_smul' := fun r y => by simp [defect, mul_sub] }
      map_add' := fun x y => LinearMap.ext fun z => by
        change ev (defect τ' (x+y) z) = ev (defect τ' x z) + ev (defect τ' y z)
        simp [defect, add_lie, sub_add_sub_comm]
      map_smul' := fun r x => LinearMap.ext fun z => by
        change ev (defect τ' (r • x) z) = r • ev (defect τ' x z)
        simp [defect, smul_lie, mul_sub] }

theorem liftedPoissonDefectAt_apply (w : SymplecticForm E M) (τ : D →ₗ[ℝ] A)
    (p : M) (X Y : GroupLieAlgebra ID G) :
    liftedPoissonDefectAt w τ p X Y = τ (lieBracketAtUnit (D := D) (G := G) X Y) p -
      poissonBracket w (τ X) (τ Y) p := rfl

theorem liftedPoissonDefectAt_alt (w : SymplecticForm E M) (τ : D →ₗ[ℝ] A) (p : M) :
    (liftedPoissonDefectAt (G := G) w τ p).IsAlt := by
  intro X
  let τ' : GroupLieAlgebra ID G →ₗ[ℝ] Ch26PoissonFunctions w := τ
  have he : defect τ' X X = 0 := by simp [defect]
  exact congrArg (fun f : Ch26PoissonFunctions w => f.toSmooth p) he

theorem liftedPoissonDefectAt_cocycle (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (τ : D →ₗ[ℝ] A)
    (hτ : ∀ X p, hamiltonianVector w (τ X) p = ψ.fundamental X p)
    (p : M) (X Y Z : GroupLieAlgebra ID G) :
    liftedPoissonDefectAt w τ p ⁅X,Y⁆ Z + liftedPoissonDefectAt w τ p ⁅Y,Z⁆ X +
      liftedPoissonDefectAt w τ p ⁅Z,X⁆ Y = 0 := by
  let τ' : GroupLieAlgebra ID G →ₗ[ℝ] Ch26PoissonFunctions w := τ
  have hc (x y z : GroupLieAlgebra ID G) : ⁅defect τ' x y,τ' z⁆ = 0 := by
    let a := (defect τ' x y).toSmooth
    have ha (q : M) : hamiltonianVector w a q = 0 :=
      (hamiltonianVector_eq_zero_iff w a).mpr
        (liftedPoissonDefect_mfderiv_zero ψ w τ hτ x y) q
    apply ContMDiffMap.ext
    intro q
    change (w.form q) ![hamiltonianVector w a q,hamiltonianVector w (τ z) q] = 0
    rw [ha]
    exact (w.form q).map_coord_zero (i := 0) rfl
  exact congrArg (fun f : Ch26PoissonFunctions w => f.toSmooth p)
    (centralDefect_cyclic τ' hc X Y Z)

/-- The actual H² assumption supplies the printed correction at each point.
Smooth dependence of that correction on the base is a separate step. -/
theorem liftedPoissonDefectAt_is_coboundary (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (τ : D →ₗ[ℝ] A)
    (hτ : ∀ X p, hamiltonianVector w (τ X) p = ψ.fundamental X p)
    (hH : LieH2Vanishes (D := D) (G := G)) (p : M) :
    ∃ β : Module.Dual ℝ D, ∀ X Y : D,
      τ (lieBracketAtUnit (D := D) (G := G) X Y) p - poissonBracket w (τ X) (τ Y) p =
        -β (lieBracketAtUnit (D := D) (G := G) X Y) := by
  obtain ⟨β, hβ⟩ := hH (liftedPoissonDefectAt (G := G) w τ p)
    (liftedPoissonDefectAt_alt w τ p) (liftedPoissonDefectAt_cocycle ψ w τ hτ p)
  exact ⟨β,hβ⟩

#print axioms liftedPoissonDefectAt_is_coboundary

#print axioms liftedPoissonDefectAt_apply
#print axioms liftedPoissonDefectAt_alt
#print axioms liftedPoissonDefectAt_cocycle
end Geometry
end CannasHarness.Smooth.Ch26MomentExistence
