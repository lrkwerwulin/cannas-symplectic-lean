import CannasHarness.NativeFixedPointJointSplit
import CannasHarness.NativeUnitaryEigencharacter

noncomputable section
open scoped InnerProductSpace Manifold ContDiff
open Module.End Submodule

namespace CannasHarness.NativeDelzant

section Transfer
variable {G E : Type*} [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℂ E] [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E]

omit [FiniteDimensional ℂ E] in
theorem unitaryCore_jointEigenvalue_character (Q : InnerProductSpace.Core ℂ E)
    (ρ : G →* (E →ₗ[ℂ] E))
    (u : ∀ t x y, Q.inner (ρ t x) (ρ t y) = Q.inner x y)
    (x : E) (hx : x ≠ 0) (hc : Continuous fun t : G => ρ t x)
    (χ : G → ℂ) (hχ : ∀ t, ρ t x = χ t • x) :
    χ 1 = 1 ∧ (∀ s t, χ (s * t) = χ s * χ t) ∧ (∀ t, ‖χ t‖ = 1) ∧ Continuous χ := by
  letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
  letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
  let e : HermitianCarrier E ≃ₗ[ℂ] E := (carrierEquiv E).linearEquiv ℂ
  let σ : G →* (HermitianCarrier E →ₗ[ℂ] HermitianCarrier E) :=
    { toFun := fun t => e.symm.toLinearMap.comp ((ρ t).comp e.toLinearMap)
      map_one' := by
        ext y
        change e.symm (ρ 1 (e y)) = y
        rw [map_one]
        exact e.symm_apply_apply y
      map_mul' := by
        intro a b
        ext y
        change e.symm (ρ (a * b) (e y)) = e.symm (ρ a (e (e.symm (ρ b (e y)))))
        rw [e.apply_symm_apply, map_mul]
        rfl }
  have hu (t : G) (y z : HermitianCarrier E) :
      inner ℂ (σ t y) (σ t z) = inner ℂ y z := by
    change Q.inner (e (e.symm (ρ t (e y)))) (e (e.symm (ρ t (e z)))) =
      Q.inner (e y) (e z)
    rw [e.apply_symm_apply, e.apply_symm_apply, u]
  have hy : e.symm x ≠ 0 := by
    intro he
    apply hx
    have := congrArg e he
    simpa only [e.apply_symm_apply, map_zero] using this
  have hc' : Continuous (fun t : G => σ t (e.symm x)) := by
    convert (liftedHermitianCompare Q).continuous.comp hc using 1
    funext t
    change e.symm (ρ t (e (e.symm x))) = e.symm (ρ t x)
    rw [e.apply_symm_apply]
  have hχ' (t : G) : σ t (e.symm x) = χ t • e.symm x := by
    change e.symm (ρ t (e (e.symm x))) = χ t • e.symm x
    rw [e.apply_symm_apply, hχ, map_smul]
  exact unitary_jointEigenvalue_character σ hu (e.symm x) hy hc' χ hχ'
end Transfer

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold (𝓘(ℝ, E)) ∞ M]
    [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- The scalar labels of the original tangent action on nonzero joint
eigenvectors are continuous characters with values of modulus one. -/
theorem torusFixedPointRepresentation_unitaryCharacters
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (w : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) w.form = w.form) :
    ∃ (K : E →ₗ[ℝ] E) (hK : ∀ u, K (K u) = -u),
      letI : Module ℂ E := polarComplexModule K hK
      ∃ R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E),
        (∀ t u, R t u = torusFixedPointRepresentation x hx h t u) ∧
        (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, Module.End.eigenspace (R t) (χ t)) = ⊤ ∧
        ∀ (v : E) (_ : v ≠ 0) (χ : Multiplicative (UnitTorus n) → ℂ),
          (∀ t, R t v = χ t • v) →
          χ 1 = 1 ∧ (∀ s t, χ (s * t) = χ s * χ t) ∧ (∀ t, ‖χ t‖ = 1) ∧ Continuous χ := by
  obtain ⟨K, hK, Q, R, _, hR, hInv⟩ :=
    torusFixedPointRepresentation_unitaryCore x hx h w hw
  letI : Module ℂ E := polarComplexModule K hK
  letI : FiniteDimensional ℂ E := polarComplex_finite K hK
  letI : IsScalarTower ℝ ℂ E := polarComplex_scalarTower K hK
  refine ⟨K, hK, R, hR, unitaryCore_jointSpan Q R hInv, ?_⟩
  intro v hv χ hχ
  have hvcont : Continuous (fun t : UnitTorus n =>
      torusFixedPointRepresentation x hx h (Multiplicative.ofAdd t) v) :=
    continuous_clm_apply.mp (torusFixedPointRepresentation_continuous x hx h) v
  have hvcont' : Continuous (fun t : Multiplicative (UnitTorus n) => R t v) := by
    have ht : Continuous (Multiplicative.toAdd : Multiplicative (UnitTorus n) → UnitTorus n) :=
      continuous_id
    convert hvcont.comp ht using 1
    funext t
    change R t v = torusFixedPointRepresentation x hx h t v
    exact hR t v
  exact unitaryCore_jointEigenvalue_character Q R hInv v hv hvcont' χ hχ
end Native
end CannasHarness.NativeDelzant
