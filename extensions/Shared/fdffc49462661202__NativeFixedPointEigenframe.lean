import CannasHarness.NativeUnitaryWeightFrame

noncomputable section
open scoped InnerProductSpace BigOperators Manifold ContDiff
open Module.End Submodule

namespace CannasHarness.NativeDelzant

section Transport
variable {G E : Type*} [Monoid G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℂ E] [FiniteDimensional ℂ E]
  [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E] in
theorem unitaryCore_weightFrame (Q : InnerProductSpace.Core ℂ E)
    (ρ : G →* (E →ₗ[ℂ] E))
    (u : ∀ t x y, Q.inner (ρ t x) (ρ t y) = Q.inner x y)
    (hc : Nat.card (nonzeroJointScalarLabels ρ) = Module.finrank ℂ E) :
    ∃ b : Module.Basis (nonzeroJointScalarLabels ρ) ℂ E,
      (∀ χ ψ, Q.inner (b χ) (b ψ) = (by classical exact if χ = ψ then 1 else 0)) ∧
      (∀ χ t, ρ t (b χ) = χ.val t • b χ) ∧
      ∀ χ (v : E), (∀ t, ρ t v = χ.val t • v) ↔ ∃ c : ℂ, c • b χ = v := by
  classical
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
  have huy (t : G) (x y : HermitianCarrier E) :
      inner ℂ (σ t x) (σ t y) = inner ℂ x y := by
    change Q.inner (e (e.symm (ρ t (e x)))) (e (e.symm (ρ t (e y)))) =
      Q.inner (e x) (e y)
    rw [e.apply_symm_apply, e.apply_symm_apply, u]
  have commute (t : G) (x : HermitianCarrier E) : e (σ t x) = ρ t (e x) :=
    e.apply_symm_apply _
  have read (χ : G → ℂ) (v : HermitianCarrier E) :
      (∀ t, σ t v = χ t • v) ↔ ∀ t, ρ t (e v) = χ t • e v := by
    constructor
    · intro h t
      rw [← commute, h, map_smul]
    · intro h t
      apply e.injective
      rw [commute, map_smul, h]
  let f : nonzeroJointScalarLabels ρ → nonzeroJointScalarLabels σ := fun χ =>
    ⟨χ.val, by
      obtain ⟨x,hx,hχ⟩ := χ.property
      refine ⟨e.symm x, ?_, (read χ.val (e.symm x)).2 ?_⟩
      · intro he
        apply hx
        have := congrArg e he
        simpa only [e.apply_symm_apply, map_zero] using this
      · simpa only [e.apply_symm_apply] using hχ⟩
  let g : nonzeroJointScalarLabels σ → nonzeroJointScalarLabels ρ := fun χ =>
    ⟨χ.val, by
      obtain ⟨x,hx,hχ⟩ := χ.property
      refine ⟨e x, ?_, (read χ.val x).1 hχ⟩
      intro he
      apply hx
      have := congrArg e.symm he
      simpa only [e.symm_apply_apply, map_zero] using this⟩
  let eqv : nonzeroJointScalarLabels ρ ≃ nonzeroJointScalarLabels σ :=
    ⟨f,g,fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
  letI : Finite (nonzeroJointScalarLabels σ) := (finite_nonzeroJointScalarLabels σ huy).1
  letI : Fintype (nonzeroJointScalarLabels σ) := Fintype.ofFinite _
  have heq : Fintype.card (nonzeroJointScalarLabels σ) =
      Module.finrank ℂ (HermitianCarrier E) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eqv, hc, e.finrank_eq]
  obtain ⟨b,hb,hl⟩ := unitary_joint_weights_frame σ huy heq
  let B := (b.toBasis.reindex eqv.symm).map e
  have hB (χ : nonzeroJointScalarLabels ρ) : B χ = e (b (eqv χ)) := by
    simp [B]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro χ ψ
    rw [hB, hB]
    change inner ℂ (b (eqv χ)) (b (eqv ψ)) = _
    rw [b.inner_eq_ite]
    simp only [Equiv.apply_eq_iff_eq]
  · intro χ t
    rw [hB]
    exact (read χ.val (b (eqv χ))).1 (hb (eqv χ)) t
  · intro χ v
    rw [hB]
    constructor
    · intro h
      have h' : ∀ t, σ t (e.symm v) = (eqv χ).val t • e.symm v :=
        (read χ.val (e.symm v)).2 (by simpa only [e.apply_symm_apply] using h)
      obtain ⟨c,hc⟩ := (hl (eqv χ) _).1 h'
      exact ⟨c, by simpa only [map_smul, e.apply_symm_apply] using congrArg e hc⟩
    · rintro ⟨c, rfl⟩
      have h' := (read χ.val (b (eqv χ))).1 (hb (eqv χ))
      intro t
      rw [map_smul, h', smul_comm c (χ.val t)]
end Transport

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [PreconnectedSpace M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [FaithfulSMul (Multiplicative (UnitTorus n)) M]
    [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold (𝓘(ℝ, E)) ∞ M]
    [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- The genuine tangent representation, original symplectic form, orthonormal
weight lines and integral lattice equivalence are all carried by one choice. -/
theorem torusFixedPointRepresentation_weightEigenframe
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (ω' : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) ω'.form = ω'.form)
    (hd : Module.finrank ℝ E = 2*n) :
    ∃ (K : E →ₗ[ℝ] E) (hK : ∀ u, K (K u) = -u),
      letI : Module ℂ E := polarComplexModule K hK
      ∃ (Q : InnerProductSpace.Core ℂ E)
        (R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E)),
        (∀ u v, Q.inner u v = ⟨Smooth.Form.eval₂ ω'.form x u (K v),
          Smooth.Form.eval₂ ω'.form x u v⟩) ∧
        (∀ t u, R t u = torusFixedPointRepresentation x hx h t u) ∧
        Nat.card (nonzeroJointScalarLabels R) = n ∧
        ∃ (b : Module.Basis (nonzeroJointScalarLabels R) ℂ E)
          (w : nonzeroJointScalarLabels R → Fin n → ℤ),
          (∀ χ ψ, Q.inner (b χ) (b ψ) = (by classical exact if χ = ψ then 1 else 0)) ∧
          (∀ χ t, R t (b χ) = χ.val t • b χ) ∧
          (∀ χ (v : E), (∀ t, R t v = χ.val t • v) ↔ ∃ c : ℂ, c • b χ = v) ∧
          (∀ (χ : nonzeroJointScalarLabels R) (r : Fin n → ℝ),
            χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
              Complex.exp (∑ j, (r j : ℂ) * (w χ j : ℂ) * (2 * Real.pi * Complex.I))) ∧
          ∃ Z : (Fin n → ℤ) ≃ₗ[ℤ] (nonzeroJointScalarLabels R → ℤ),
            Z.toLinearMap = integerWeightMap w := by
  classical
  obtain ⟨K,hK,Q,R,hQ,hR,hInv⟩ := torusFixedPointRepresentation_unitaryCore x hx h ω' hw
  letI : Module ℂ E := polarComplexModule K hK
  letI : FiniteDimensional ℂ E := polarComplex_finite K hK
  letI : IsScalarTower ℝ ℂ E := polarComplex_scalarTower K hK
  have hs := unitaryCore_jointSpan Q R hInv
  obtain ⟨hfin,hupper⟩ := unitaryCore_finite_nonzeroJointScalarLabels Q R hInv
  letI : Finite (nonzeroJointScalarLabels R) := hfin
  have hwts (χ : nonzeroJointScalarLabels R) :
      ∃ k : Fin n → ℤ, ∀ r : Fin n → ℝ,
        χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
          Complex.exp (∑ j, (r j : ℂ) * (k j : ℂ) * (2 * Real.pi * Complex.I)) := by
    obtain ⟨v,hv,hχ⟩ := χ.property
    have hvcont : Continuous (fun t : UnitTorus n =>
        torusFixedPointRepresentation x hx h (Multiplicative.ofAdd t) v) :=
      continuous_clm_apply.mp (torusFixedPointRepresentation_continuous x hx h) v
    have hvcont' : Continuous (fun t : Multiplicative (UnitTorus n) => R t v) := by
      have ht : Continuous (Multiplicative.toAdd : Multiplicative (UnitTorus n) → UnitTorus n) :=
        continuous_id
      convert hvcont.comp ht using 1
      funext t
      exact hR t v
    obtain ⟨h1,hm,_,hc⟩ := unitaryCore_jointEigenvalue_character Q R hInv v hv hvcont' χ.val hχ
    exact unitTorus_character_integerWeights _ hc h1 hm
  letI : IsManifold MI 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hinj : Function.Injective R := by
    intro s t he
    apply torusFixedPointRepresentation_injective x hx h
    ext v
    rw [← hR, ← hR, he]
  have hdim : Module.finrank ℂ E = n := by
    have hf := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex, hd] at hf
    omega
  choose w hsact using hwts
  have hlower := faithful_weightCount_ge R hinj hs w hsact
  have heq : Nat.card (nonzeroJointScalarLabels R) = n :=
    le_antisymm (hupper.trans_eq hdim) hlower
  obtain ⟨b,hbb,hbe,hbl⟩ := unitaryCore_weightFrame Q R hInv (heq.trans hdim.symm)
  obtain ⟨B,hB,hZ⟩ := faithful_weightMap_realEquiv_integerInverse R hinj hs w hsact heq
  exact ⟨K,hK,Q,R,hQ,hR,heq,b,w,hbb,hbe,hbl,hsact,integerWeightMap_equiv w B hB hZ⟩
end Native

end CannasHarness.NativeDelzant
