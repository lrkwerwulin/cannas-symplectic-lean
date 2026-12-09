import CannasHarness.NativeUnitaryContinuity
import CannasHarness.NativeUnitaryJointSplit

noncomputable section
open scoped InnerProductSpace Manifold ContDiff
open Module.End Submodule

namespace CannasHarness.NativeDelzant

section Transport
variable {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℂ E] [FiniteDimensional ℂ E]
  [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem unitaryCore_jointSpan (Q : InnerProductSpace.Core ℂ E)
    (ρ : G →* (E →ₗ[ℂ] E))
    (u : ∀ t x y, Q.inner (ρ t x) (ρ t y) = Q.inner x y) :
    (⨆ χ : G → ℂ, ⨅ t, Module.End.eigenspace (ρ t) (χ t)) = ⊤ := by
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
  have hs := unitary_jointSpan σ hu
  apply top_unique
  have htop : (⊤ : Submodule ℂ E) = Submodule.map e.toLinearMap (⊤ : Submodule ℂ (HermitianCarrier E)) := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  rw [htop, ← hs, Submodule.map_iSup]
  apply iSup_le
  intro χ
  refine le_trans ?_ (le_iSup (fun ψ : G → ℂ => ⨅ t, Module.End.eigenspace (ρ t) (ψ t)) χ)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [Submodule.mem_iInf] at hy ⊢
  intro t
  have h := Module.End.mem_eigenspace_iff.mp (hy t)
  apply Module.End.mem_eigenspace_iff.mpr
  change e.symm (ρ t (e y)) = χ t • y at h
  change ρ t (e y) = χ t • e y
  have he := congrArg e h
  simpa only [e.apply_symm_apply, map_smul] using he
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

/-- Simultaneous eigenspaces span the actual tangent at the fixed point
for its induced complex structure and the original derivative action. -/
theorem torusFixedPointRepresentation_jointSpan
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
        (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, Module.End.eigenspace (R t) (χ t)) = ⊤ := by
  obtain ⟨K, hK, Q, R, _, hR, hInv⟩ :=
    torusFixedPointRepresentation_unitaryCore x hx h w hw
  letI : Module ℂ E := polarComplexModule K hK
  letI : FiniteDimensional ℂ E := polarComplex_finite K hK
  letI : IsScalarTower ℝ ℂ E := polarComplex_scalarTower K hK
  exact ⟨K, hK, R, hR, unitaryCore_jointSpan Q R hInv⟩
end Native
end CannasHarness.NativeDelzant
