import CannasHarness.CodexAIGCUnnumbered26CE
import CannasHarness.CodexAIGCUnnumbered26

/-! §26.2, PDF 173 b009: the actual first Chevalley quotient for the
existing signed differential is the annihilator of the bracket span. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch26CEH1

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The actual real span of brackets in the Lie-algebra tangent space. -/
def commutatorSpan : Submodule ℝ D :=
  Submodule.span ℝ {z | ∃ X Y : D, lieBracketAtUnit (G := G) X Y = z}

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The prior moment-map model's annihilator kills the entire bracket span,
not just a formally specified list of generators. -/
theorem mem_commutatorAnnihilator_iff (c : D →L[ℝ] ℝ) :
    c ∈ ch26CommutatorAnnihilator (D := D) (G := G) ↔
      ∀ z ∈ commutatorSpan (G := G), c z = 0 := by
  constructor
  · intro hc z hz
    have hle : commutatorSpan (G := G) ≤ LinearMap.ker c.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro u ⟨X,Y,rfl⟩
      exact hc X Y
    exact hle hz
  · intro h X Y
    exact h _ (Submodule.subset_span ⟨X,Y,rfl⟩)

/-- Native one-cochains are exactly the continuous covectors. -/
def covectorEquiv : (D →L[ℝ] ℝ) ≃ₗ[ℝ] Ch26ChevalleyCochain D 1 :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := D) (F := ℝ)
    (0 : Fin 1)).toLinearEquiv

theorem covectorEquiv_apply (c : D →L[ℝ] ℝ) (u : Fin 1 → D) :
    covectorEquiv c u = c (u 0) := rfl

/-- In source degree one exactly one pair survives the signed formula. -/
theorem ceOne_apply (δ : Ch26ChevalleyDifferential (D := D) G) (c : D →L[ℝ] ℝ)
    (v : Fin 2 → D) :
    δ.d 1 (covectorEquiv c) v = -c (lieBracketAtUnit (G := G) (v 0) (v 1)) := by
  rw [δ.formula_succ 0]
  simp [ch26ChevalleyEvalSucc, Fin.sum_univ_two, covectorEquiv_apply]

theorem ceOne_cocycle_iff (δ : Ch26ChevalleyDifferential (D := D) G) (c : D →L[ℝ] ℝ) :
    covectorEquiv c ∈ LinearMap.ker (δ.d 1) ↔ c ∈ ch26CommutatorAnnihilator (D := D) (G := G) := by
  constructor
  · intro hc X Y
    have h : δ.d 1 (covectorEquiv c) = 0 := hc
    have hv := congrArg (fun a : Ch26ChevalleyCochain D 2 => a ![X,Y]) h
    simpa [ceOne_apply] using hv
  · intro hc
    change δ.d 1 (covectorEquiv c) = 0
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ceOne_apply, hc (v 0) (v 1)]
    simp

/-- The signed differential on constants is zero, hence no boundaries in H¹. -/
theorem ceOne_boundary_eq_bot (δ : Ch26ChevalleyDifferential (D := D) G) :
    δ.boundary 1 = ⊥ := by
  change LinearMap.range (δ.d 0) = ⊥
  rw [δ.d_zero, LinearMap.range_zero]

/-- The literal degree-one cohomology quotient equals the actual bracket
annihilator. It applies to the existing CE realization with the true
signed formula; it does not assume the conclusion or prove existence of
that realization in every degree. -/
def ceH1Equiv (δ : Ch26ChevalleyDifferential (D := D) G) :
    Ch26ChevalleyCohomology (D := D) δ 1 ≃ₗ[ℝ] ch26CommutatorAnnihilator (D := D) (G := G) := by
  have hb : (δ.boundary 1).comap (LinearMap.ker (δ.d 1)).subtype = ⊥ := by
    rw [ceOne_boundary_eq_bot, Submodule.comap_bot]
    exact Submodule.ker_subtype (LinearMap.ker (δ.d 1))
  let K : Submodule ℝ (Ch26ChevalleyCochain D 1) := LinearMap.ker (δ.d 1)
  let N : Submodule ℝ K := (δ.boundary 1).comap K.subtype
  have hb' : N = ⊥ := hb
  let e := Submodule.quotEquivOfEqBot (R := ℝ) (M := ↥K) N hb'
  let L : LinearMap.ker (δ.d 1) ≃ₗ[ℝ] ch26CommutatorAnnihilator (D := D) (G := G) :=
    { toFun := fun a => ⟨covectorEquiv.symm a.1, (ceOne_cocycle_iff δ _).mp (by rw [covectorEquiv.apply_symm_apply]; exact a.2)⟩
      invFun := fun c => ⟨covectorEquiv c.1, (ceOne_cocycle_iff δ _).mpr c.2⟩
      left_inv := fun a => Subtype.ext (covectorEquiv.apply_symm_apply a.1)
      right_inv := fun c => Subtype.ext (covectorEquiv.symm_apply_apply c.1)
      map_add' := fun a b => Subtype.ext (covectorEquiv.symm.map_add a.1 b.1)
      map_smul' := fun r a => Subtype.ext (covectorEquiv.symm.map_smul r a.1) }
  exact e.trans L

/-- The quotient equivalence takes the class of a degree-one cocycle
to its literal covector, evaluated in the unique slot. -/
theorem ceH1Equiv_mk (δ : Ch26ChevalleyDifferential (D := D) G)
    (a : LinearMap.ker (δ.d 1)) :
    (ceH1Equiv δ (Submodule.Quotient.mk a)).1 = covectorEquiv.symm a.1 := rfl

#print axioms commutatorSpan
#print axioms mem_commutatorAnnihilator_iff
#print axioms covectorEquiv
#print axioms ceOne_apply
#print axioms ceOne_cocycle_iff
#print axioms ceOne_boundary_eq_bot
#print axioms ceH1Equiv
#print axioms ceH1Equiv_mk

end CannasHarness.Smooth.Ch26CEH1
