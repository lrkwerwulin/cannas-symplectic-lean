import CannasHarness.Chapter26AlgebraicCohomologyQuotient

/-! The author's degree-one identification, for any real Lie algebra. This is a
linear equivalence on the genuine cohomology quotient, not a vanishing predicate. -/

open Set

namespace CannasHarness.Chapter26AlgebraicCE

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- Actual algebraic covectors correspond linearly to alternating one-cochains. -/
noncomputable def cochainOneCovector : Cochain 𝔤 1 ≃ₗ[ℝ] Module.Dual ℝ 𝔤 where
  toEquiv := (AlternatingMap.ofSubsingleton ℝ 𝔤 ℝ (0 : Fin 1)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cochainOneCovector_apply (c : Cochain 𝔤 1) (x : 𝔤) :
    cochainOneCovector c x = c (oneArg x) := rfl

@[simp] theorem cochainOneCovector_symm_apply (c : Module.Dual ℝ 𝔤) (v : Fin 1 → 𝔤) :
    cochainOneCovector.symm c v = c (v 0) := rfl

/-- The actual linear span of Lie brackets. -/
def commutatorSpan (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] : Submodule ℝ 𝔤 :=
  Submodule.span ℝ (range (fun p : 𝔤 × 𝔤 => ⁅p.1, p.2⁆))

theorem bracket_mem_commutatorSpan (x y : 𝔤) : ⁅x,y⁆ ∈ commutatorSpan 𝔤 :=
  Submodule.subset_span ⟨(x,y),rfl⟩

/-- Jacobi implies the original bracket span is a Lie ideal. -/
theorem lie_mem_commutatorSpan (x : 𝔤) {y : 𝔤} (hy : y ∈ commutatorSpan 𝔤) :
    ⁅x,y⁆ ∈ commutatorSpan 𝔤 := by
  let F : 𝔤 →ₗ[ℝ] 𝔤 :=
    { toFun y := ⁅x,y⁆
      map_add' _ _ := lie_add _ _ _
      map_smul' _ _ := lie_smul _ _ _ }
  have e : commutatorSpan 𝔤 ≤ (commutatorSpan 𝔤).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    change ⁅x,⁅u,v⁆⁆ ∈ commutatorSpan 𝔤
    rw [leibniz_lie]
    exact (commutatorSpan 𝔤).add_mem (bracket_mem_commutatorSpan ⁅x,u⁆ v)
      (bracket_mem_commutatorSpan u ⁅x,v⁆)
  exact e hy

theorem one_cycle_iff_annihilates_commutator (c : Cochain 𝔤 1) :
    c ∈ Cycles 𝔤 1 ↔ cochainOneCovector c ∈ (commutatorSpan 𝔤).dualAnnihilator := by
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro h z hz
    have e : commutatorSpan 𝔤 ≤ LinearMap.ker (cochainOneCovector c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y⟩,rfl⟩
      have hxy := congrArg (fun a : Cochain 𝔤 2 => a (twoArgs x y)) h
      rw [delta_one_printed, AlternatingMap.zero_apply] at hxy
      exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hxy)
    exact LinearMap.mem_ker.mp (e hz)
  · intro h
    apply AlternatingMap.ext
    intro v
    rw [← twoArgs_surjective v, delta_one_printed, AlternatingMap.zero_apply]
    exact neg_eq_zero.mpr (h _ (bracket_mem_commutatorSpan _ _))

noncomputable def cyclesOneEquivAnnihilator :
    Cycles 𝔤 1 ≃ₗ[ℝ] (commutatorSpan 𝔤).dualAnnihilator :=
  cochainOneCovector.ofSubmodules _ _ (by
    ext φ
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact (one_cycle_iff_annihilates_commutator c).mp hc
    · intro h
      refine ⟨cochainOneCovector.symm φ, (one_cycle_iff_annihilates_commutator _).mpr ?_, by simp⟩
      simpa using h)

/-- The book's identification of the actual first cohomology with the annihilator of its
literal bracket ideal. -/
noncomputable def cohomologyOneEquivAnnihilator :
    Cohomology 𝔤 1 ≃ₗ[ℝ] (commutatorSpan 𝔤).dualAnnihilator :=
  (QuotientSupport.ofBot (Cycles 𝔤 1) (Boundaries 𝔤 1)
    (boundaries_one_eq_bot (𝔤 := 𝔤))).trans (cyclesOneEquivAnnihilator (𝔤 := 𝔤))

theorem cohomologyOneEquivAnnihilator_class (c : Cycles 𝔤 1) (x : 𝔤) :
    (cohomologyOneEquivAnnihilator (classOf 1 c)).1 x = c.1 (oneArg x) := by
  rw [cohomologyOneEquivAnnihilator, LinearEquiv.trans_apply, classOf, QuotientSupport.ofBot_project]
  rfl

/-- Equivalently the ordinary real algebraic dual of the true abelianization. -/
noncomputable def cohomologyOneEquivAbelianizationDual :
    Cohomology 𝔤 1 ≃ₗ[ℝ] Module.Dual ℝ (𝔤 ⧸ commutatorSpan 𝔤) :=
  cohomologyOneEquivAnnihilator.trans (commutatorSpan 𝔤).dualQuotEquivDualAnnihilator.symm

theorem cohomologyOneEquivAbelianizationDual_class (c : Cycles 𝔤 1) (x : 𝔤) :
    cohomologyOneEquivAbelianizationDual (classOf 1 c)
      (Submodule.Quotient.mk x) = c.1 (oneArg x) := by
  change (commutatorSpan 𝔤).dualQuotEquivDualAnnihilator.symm
    (cohomologyOneEquivAnnihilator (classOf 1 c)) (Submodule.Quotient.mk x) = _
  rw [Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk]
  exact cohomologyOneEquivAnnihilator_class c x

theorem cohomologyOne_subsingleton_iff_perfect :
    Subsingleton (Cohomology 𝔤 1) ↔ commutatorSpan 𝔤 = ⊤ := by
  rw [cohomologyOneEquivAnnihilator.toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, Submodule.dualAnnihilator_eq_bot_iff]

end CannasHarness.Chapter26AlgebraicCE

#print axioms CannasHarness.Chapter26AlgebraicCE.cohomologyOneEquivAnnihilator_class
#print axioms CannasHarness.Chapter26AlgebraicCE.cohomologyOneEquivAbelianizationDual_class
#print axioms CannasHarness.Chapter26AlgebraicCE.cohomologyOne_subsingleton_iff_perfect
