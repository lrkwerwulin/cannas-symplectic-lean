import CannasHarness.CodexAIGCUnnumbered15ZeroComparison
import CannasHarness.CodexAIGCUnnumbered15SameAtlasDolbeault
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! §15.2: comparison of the original concrete degree-zero Dolbeault
quotient with the existing holomorphic-functions carrier and actual sheaf H⁰. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped ContDiff Manifold
open CategoryTheory CategoryTheory.Abelian Set

namespace CannasHarness.Smooth

variable {C X : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
  [FiniteDimensional ℝ C] [TopologicalSpace X] [ChartedSpace C X]
  [IsManifold 𝓘(ℝ, C) ∞ X]

/-- Identifies the actual zero-form with its scalar values on the empty tuple. -/
def functionZeroFormLinearEquiv : (X → ℂ) ≃ₗ[ℂ] ComplexForm C X 0 where
  toFun := complexFunctionZeroForm
  invFun α := fun p => α p 0
  left_inv f := rfl
  right_inv α := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg (α p) (Subsingleton.elim 0 v)
  map_add' f g := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  map_smul' c f := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

/-- The chart smoothness in the original definition is exactly smoothness
of the corresponding scalar function, with no chart or carrier replaced. -/
theorem complexFunctionZeroForm_isSmooth_iff (f : X → ℂ) :
    ComplexForm.IsSmooth (complexFunctionZeroForm (C := C) f) ↔
      ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, ℂ) ∞ f := by
  let L := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ C ℂ (Fin 0)
  have coord (p : X) : ComplexForm.inChart (complexFunctionZeroForm (C := C) f) p =
      L ∘ (f ∘ (chartAt C p).symm) := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  constructor
  · intro hs
    apply contMDiff_sameAtlas_iff_chart_contDiffAt.mpr
    intro p
    have ht := (chartAt C p).map_source (mem_chart_source C p)
    have hf := (hs p).contDiffAt ((chartAt C p).open_target.mem_nhds ht)
    rw [coord] at hf
    have hc := L.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      (x := chartAt C p p) hf
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hc
  · intro hf p
    rw [coord]
    apply L.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    apply contMDiffOn_iff_contDiffOn.mp
    have hf' : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, ℂ) ∞ f (univ : Set X) := hf.contMDiffOn
    have hc : ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, C) ∞ (chartAt C p).symm (chartAt C p).target :=
      contMDiffOn_chart_symm
    exact hf'.comp hc (mapsTo_univ _ _)

/-- Every degree-zero form has bidegree (0,0). -/
theorem complexForm_hasBidegree_zero_zero (J : AlmostComplexStructure C X)
    (α : ComplexForm C X 0) : ComplexForm.HasBidegree J 0 0 α := by
  simp [ComplexForm.HasBidegree]

private def zeroBoundaryQuotientEquiv
    {V : Type*} [AddCommGroup V] [Module ℂ V] (cycles : Submodule ℂ V) :
    cohomologyQuotient cycles ⊥ ≃ₗ[ℂ] cycles :=
  Submodule.quotEquivOfEqBot _ ((Submodule.comap_bot cycles.subtype).trans
    (LinearMap.ker_eq_bot.mpr cycles.subtype_injective))

/-- The actual quotient is canonically its actual cocycle submodule in
degree zero: the native boundary submodule is definitionally zero. -/
def dolbeaultDegreeZeroQuotientEquivCycles (J : AlmostComplexStructure C X) :
    DolbeaultCohomology J 0 0 ≃ₗ[ℂ] dolbeaultCocycles J 0 0 :=
  zeroBoundaryQuotientEquiv (dolbeaultCocycles J 0 0)

section ActualComparison
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (HolomorphicChartModel n) M]
  [IsManifold 𝓘(ℝ, HolomorphicChartModel n) ∞ M]
  [IsManifold 𝓘(ℂ, HolomorphicChartModel n) ∞ M]
local notation "D" => HolomorphicChartModel n

/-- The native span of smooth closed zero-forms is already the image
submodule of holomorphic functions. In particular, taking a span introduces
no new classes. -/
theorem dolbeaultDegreeZeroCocycles_eq_map_holomorphic
    (J : AlmostComplexStructure D M)
    (hJ : ∀ (p : M) (u : TangentSpace 𝓘(ℝ, D) p),
      let de : D →L[ℝ] D := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (chartAt D p) p
      de (J.endomorphism p u) = Complex.I • de u) :
    dolbeaultCocycles J 0 0 =
      (globalHolomorphicFunctions (n := n) (X := M)).map
        (functionZeroFormLinearEquiv (C := D) (X := M)).toLinearMap := by
  let e := functionZeroFormLinearEquiv (C := D) (X := M)
  let H := globalHolomorphicFunctions (n := n) (X := M)
  unfold dolbeaultCocycles
  apply Submodule.span_eq_of_le
  · intro α hα
    have hα' : ComplexForm.IsSmooth α ∧ ComplexForm.HasBidegree J 0 0 α ∧
        IsDelBar (r := 0) (s := 0) J α 0 := hα
    let f := e.symm α
    have he : complexFunctionZeroForm (C := D) f = α := e.apply_symm_apply α
    refine ⟨f, ?_, he⟩
    change ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, ℂ) ∞ f
    apply (delBar_complexFunctionZeroForm_eq_zero_iff_holomorphic J f hJ).mp
    exact ⟨(complexFunctionZeroForm_isSmooth_iff f).mp (he.symm ▸ hα'.1),
      he.symm ▸ hα'.2.2⟩
  · rintro α ⟨f, hf, rfl⟩
    apply Submodule.subset_span
    have hf' : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, ℂ) ∞ f := hf
    have hc := (delBar_complexFunctionZeroForm_eq_zero_iff_holomorphic J f hJ).mpr hf'
    exact ⟨(complexFunctionZeroForm_isSmooth_iff f).mpr hc.1,
      complexForm_hasBidegree_zero_zero J _, hc.2⟩

def dolbeaultDegreeZeroEquivGlobalHolomorphic
    (J : AlmostComplexStructure D M)
    (hJ : ∀ (p : M) (u : TangentSpace 𝓘(ℝ, D) p),
      let de : D →L[ℝ] D := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (chartAt D p) p
      de (J.endomorphism p u) = Complex.I • de u) :
    DolbeaultCohomology J 0 0 ≃ₗ[ℂ] globalHolomorphicFunctions (n := n) (X := M) :=
  (dolbeaultDegreeZeroQuotientEquivCycles J).trans
    ((functionZeroFormLinearEquiv (C := D) (X := M)).ofSubmodules
      _ _ (dolbeaultDegreeZeroCocycles_eq_map_holomorphic J hJ).symm).symm

/-- The actual degree-zero Dolbeault comparison to the actual sheaf H⁰.
It is additive: the Ext presentation in this project uses abelian sheaves,
and no complex scalar action on it is imposed here. -/
def dolbeaultDegreeZeroEquivHolomorphicSheafHZero
    [hExt : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M))]
    (J : AlmostComplexStructure D M)
    (hJ : ∀ (p : M) (u : TangentSpace 𝓘(ℝ, D) p),
      let de : D →L[ℝ] D := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (chartAt D p) p
      de (J.endomorphism p u) = Complex.I • de u) :
    DolbeaultCohomology J 0 0 ≃+
      holomorphicZeroFormSheafCohomology (n := n) (X := M) (hExt := hExt) 0 :=
  (dolbeaultDegreeZeroEquivGlobalHolomorphic J hJ).toAddEquiv.trans
    (holomorphicZeroFormSheafHZeroEquiv (n := n) (X := M)).symm

/-- Degree zero of the source comparison statement, with the same
compatibility hypothesis for the actual chart family and J. -/
theorem dolbeaultHolomorphicFunctionsComparison_degree_zero
    [hExt : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M))]
    (J : AlmostComplexStructure D M)
    (hJ : ∀ p q : M, q ∈ (chartAt D p).source →
      ∀ u : TangentSpace 𝓘(ℝ, D) q,
        let de : D →L[ℝ] D := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (chartAt D p) q
        de (J.endomorphism q u) = Complex.I • de u) :
    Nonempty (DolbeaultCohomology J 0 0 ≃
      holomorphicZeroFormSheafCohomology (n := n) (X := M) (hExt := hExt) 0) :=
  ⟨(dolbeaultDegreeZeroEquivHolomorphicSheafHZero J
      (fun p u => hJ p p (mem_chart_source D p) u)).toEquiv⟩

end ActualComparison
end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.functionZeroFormLinearEquiv
#print axioms CannasHarness.Smooth.complexFunctionZeroForm_isSmooth_iff
#print axioms CannasHarness.Smooth.complexForm_hasBidegree_zero_zero
#print axioms CannasHarness.Smooth.dolbeaultDegreeZeroQuotientEquivCycles
#print axioms CannasHarness.Smooth.dolbeaultDegreeZeroCocycles_eq_map_holomorphic
#print axioms CannasHarness.Smooth.dolbeaultDegreeZeroEquivGlobalHolomorphic
#print axioms CannasHarness.Smooth.dolbeaultDegreeZeroEquivHolomorphicSheafHZero
#print axioms CannasHarness.Smooth.dolbeaultHolomorphicFunctionsComparison_degree_zero
