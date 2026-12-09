import CannasHarness.NativeTorusLatticeCharacters
import CannasHarness.NativeFiniteJointWeights

noncomputable section
open scoped InnerProductSpace Manifold ContDiff
open Module.End Submodule

namespace CannasHarness.NativeDelzant

section Transport
variable {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℂ E] [FiniteDimensional ℂ E]
  [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem unitaryCore_finite_nonzeroJointScalarLabels (Q : InnerProductSpace.Core ℂ E)
    (ρ : G →* (E →ₗ[ℂ] E))
    (u : ∀ t x y, Q.inner (ρ t x) (ρ t y) = Q.inner x y) :
    Finite (nonzeroJointScalarLabels ρ) ∧
      Nat.card (nonzeroJointScalarLabels ρ) ≤ Module.finrank ℂ E := by
  letI : NormedAddCommGroup (HermitianCarrier E) := liftedHermitianNorm Q
  letI : InnerProductSpace ℂ (HermitianCarrier E) := liftedHermitianSpace Q
  let e : HermitianCarrier E ≃ₗ[ℂ] E := (carrierEquiv E).linearEquiv ℂ
  letI : FiniteDimensional ℂ (HermitianCarrier E) := e.symm.finiteDimensional
  let σ : G →* (HermitianCarrier E →ₗ[ℂ] HermitianCarrier E) :=
    { toFun := fun t => e.symm.toLinearMap.comp ((ρ t).comp e.toLinearMap)
      map_one' := by
        ext x
        change e.symm (ρ 1 (e x)) = x
        rw [map_one]
        exact e.symm_apply_apply x
      map_mul' := by
        intro a b
        ext x
        change e.symm (ρ (a * b) (e x)) = e.symm (ρ a (e (e.symm (ρ b (e x)))))
        rw [e.apply_symm_apply, map_mul]
        rfl }
  have hu (t : G) (x y : HermitianCarrier E) :
      inner ℂ (σ t x) (σ t y) = inner ℂ x y := by
    change Q.inner (e (e.symm (ρ t (e x)))) (e (e.symm (ρ t (e y)))) =
      Q.inner (e x) (e y)
    rw [e.apply_symm_apply, e.apply_symm_apply, u]
  let f : nonzeroJointScalarLabels ρ → nonzeroJointScalarLabels σ := fun χ =>
    ⟨χ.val, by
      obtain ⟨x,hx,hχ⟩ := χ.property
      refine ⟨e.symm x, ?_, ?_⟩
      · intro he
        apply hx
        have := congrArg e he
        simpa only [e.apply_symm_apply, map_zero] using this
      · intro t
        change e.symm (ρ t (e (e.symm x))) = χ.val t • e.symm x
        rw [e.apply_symm_apply, hχ, map_smul]⟩
  let g : nonzeroJointScalarLabels σ → nonzeroJointScalarLabels ρ := fun χ =>
    ⟨χ.val, by
      obtain ⟨x,hx,hχ⟩ := χ.property
      refine ⟨e x, ?_, ?_⟩
      · intro he
        apply hx
        have := congrArg e.symm he
        simpa only [e.symm_apply_apply, map_zero] using this
      · intro t
        have hh := hχ t
        change e.symm (ρ t (e x)) = χ.val t • x at hh
        have he := congrArg e hh
        simpa only [e.apply_symm_apply, map_smul] using he⟩
  let eqv : nonzeroJointScalarLabels ρ ≃ nonzeroJointScalarLabels σ :=
    ⟨f,g,fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
  obtain ⟨hfin,hcard⟩ := finite_nonzeroJointScalarLabels σ hu
  letI : Finite (nonzeroJointScalarLabels σ) := hfin
  refine ⟨Finite.of_injective f eqv.injective, ?_⟩
  rw [Nat.card_congr eqv, ← e.finrank_eq]
  exact hcard
end Transport

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold (𝓘(ℝ, E)) ∞ M]
    [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- Simultaneous eigencharacters of the original tangent representation give
a finite set of at most its complex dimension, and each is integral. -/
theorem torusFixedPointRepresentation_finiteIntegerWeights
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
        Finite (nonzeroJointScalarLabels R) ∧
        Nat.card (nonzeroJointScalarLabels R) ≤ Module.finrank ℂ E ∧
        ∀ χ : nonzeroJointScalarLabels R,
          ∃ k : Fin n → ℤ, ∀ r : Fin n → ℝ,
            χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
              Complex.exp (∑ j, (r j : ℂ) * (k j : ℂ) * (2 * Real.pi * Complex.I)) := by
  obtain ⟨K,hK,Q,R,_,hR,hInv⟩ := torusFixedPointRepresentation_unitaryCore x hx h w hw
  letI : Module ℂ E := polarComplexModule K hK
  letI : FiniteDimensional ℂ E := polarComplex_finite K hK
  letI : IsScalarTower ℝ ℂ E := polarComplex_scalarTower K hK
  have hspan := unitaryCore_jointSpan Q R hInv
  obtain ⟨hf,hr⟩ := unitaryCore_finite_nonzeroJointScalarLabels Q R hInv
  refine ⟨K,hK,R,hR,hspan,hf,hr,?_⟩
  intro χ
  obtain ⟨v,hv,hχ⟩ := χ.property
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
  obtain ⟨h1,hm,_,hc⟩ := unitaryCore_jointEigenvalue_character Q R hInv v hv hvcont' χ.val hχ
  exact unitTorus_character_integerWeights _ hc h1 hm
end Native
end CannasHarness.NativeDelzant
