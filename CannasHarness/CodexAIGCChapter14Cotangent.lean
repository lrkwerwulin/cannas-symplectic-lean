import CannasHarness.CodexAIGCDolbeault
import Mathlib.LinearAlgebra.Projection

/-! §14.1: the pointwise splitting of the actual complex-valued real cotangent. -/
set_option autoImplicit false
noncomputable section
namespace CannasHarness.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Ch14ComplexCovector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] ℂ

/-- The transpose action η ↦ η∘J is complex linear in η. -/
def ch14CotangentAction (J : E →L[ℝ] E) :
    Ch14ComplexCovector E →ₗ[ℂ] Ch14ComplexCovector E where
  toFun η := η.comp J
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

/-- The (1,0) and (0,1) eigenspaces, respectively for eigenvalues i and -i. -/
def ch14CotangentType (J : E →L[ℝ] E) (z : ℂ) : Submodule ℂ (Ch14ComplexCovector E) :=
  LinearMap.ker (ch14CotangentAction J - z • LinearMap.id)

theorem ch14CotangentType_mem (J : E →L[ℝ] E) (z : ℂ) (η : Ch14ComplexCovector E) :
    η ∈ ch14CotangentType J z ↔ ∀ u : E, η (J u) = z * η u := by
  let T : Ch14ComplexCovector E →ₗ[ℂ] Ch14ComplexCovector E :=
    ch14CotangentAction J - z • LinearMap.id
  change T η = 0 ↔ _
  constructor
  · intro h u
    have h' := congrArg (fun f : Ch14ComplexCovector E => f u) h
    change η (J u) - z * η u = 0 at h'
    exact sub_eq_zero.mp h'
  · intro h
    ext u
    change η (J u) - z * η u = 0
    exact sub_eq_zero.mpr (h u)

/-- The two literal projections `(Id ∓ i J^*)/2`. -/
def ch14CotangentTen (J : E →L[ℝ] E) :
    Ch14ComplexCovector E →ₗ[ℂ] Ch14ComplexCovector E :=
  (1/2 : ℂ) • (LinearMap.id - Complex.I • ch14CotangentAction J)

def ch14CotangentZeroOne (J : E →L[ℝ] E) :
    Ch14ComplexCovector E →ₗ[ℂ] Ch14ComplexCovector E :=
  (1/2 : ℂ) • (LinearMap.id + Complex.I • ch14CotangentAction J)

theorem ch14CotangentTen_apply (J : E →L[ℝ] E) (η : Ch14ComplexCovector E) (u : E) :
    ch14CotangentTen J η u = (η u - Complex.I * η (J u))/2 := by
  change (1/2 : ℂ) * (η u - Complex.I * η (J u)) = _
  ring

theorem ch14CotangentZeroOne_apply (J : E →L[ℝ] E) (η : Ch14ComplexCovector E) (u : E) :
    ch14CotangentZeroOne J η u = (η u + Complex.I * η (J u))/2 := by
  change (1/2 : ℂ) * (η u + Complex.I * η (J u)) = _
  ring

theorem ch14CotangentTen_mem (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (η : Ch14ComplexCovector E) :
    ch14CotangentTen J η ∈ ch14CotangentType J Complex.I := by
  rw [ch14CotangentType_mem]
  intro u
  rw [ch14CotangentTen_apply, ch14CotangentTen_apply, hJ, map_neg]
  have hi := Complex.I_mul_I
  linear_combination (η (J u)/2)*hi

theorem ch14CotangentZeroOne_mem (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (η : Ch14ComplexCovector E) :
    ch14CotangentZeroOne J η ∈ ch14CotangentType J (-Complex.I) := by
  rw [ch14CotangentType_mem]
  intro u
  rw [ch14CotangentZeroOne_apply, ch14CotangentZeroOne_apply, hJ, map_neg]
  have hi := Complex.I_mul_I
  linear_combination (η (J u)/2)*hi

theorem ch14Cotangent_split (J : E →L[ℝ] E) (η : Ch14ComplexCovector E) :
    ch14CotangentTen J η + ch14CotangentZeroOne J η = η := by
  ext u
  change ch14CotangentTen J η u + ch14CotangentZeroOne J η u = η u
  rw [ch14CotangentTen_apply, ch14CotangentZeroOne_apply]
  ring

theorem ch14Cotangent_disjoint (J : E →L[ℝ] E) :
    Disjoint (ch14CotangentType J Complex.I) (ch14CotangentType J (-Complex.I)) := by
  rw [Submodule.disjoint_def]
  intro η h₁ h₂
  ext u
  have h := ((ch14CotangentType_mem _ _ _).mp h₁ u).symm.trans
    ((ch14CotangentType_mem _ _ _).mp h₂ u)
  have hprod : (2 * Complex.I) * η u = 0 := by linear_combination h
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

theorem ch14Cotangent_isCompl (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u) :
    IsCompl (ch14CotangentType J Complex.I) (ch14CotangentType J (-Complex.I)) := by
  refine ⟨ch14Cotangent_disjoint J, codisjoint_iff.mpr (top_unique ?_)⟩
  intro η _
  exact Submodule.mem_sup.mpr ⟨_,ch14CotangentTen_mem J hJ η,
    _,ch14CotangentZeroOne_mem J hJ η,ch14Cotangent_split J η⟩

/-- The actual complex-linear splitting, with both components given
by the textbook projections rather than an unspecified isomorphism. -/
def ch14CotangentSplitting (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u) :
    Ch14ComplexCovector E ≃ₗ[ℂ]
      (ch14CotangentType J Complex.I × ch14CotangentType J (-Complex.I)) :=
  (Submodule.prodEquivOfIsCompl _ _ (ch14Cotangent_isCompl J hJ)).symm

theorem ch14CotangentSplitting_apply (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (η : Ch14ComplexCovector E) :
    ch14CotangentSplitting J hJ η =
      (⟨ch14CotangentTen J η, ch14CotangentTen_mem J hJ η⟩,
        ⟨ch14CotangentZeroOne J η, ch14CotangentZeroOne_mem J hJ η⟩) := by
  apply (Submodule.prodEquivOfIsCompl _ _ (ch14Cotangent_isCompl J hJ)).injective
  simp only [ch14CotangentSplitting, LinearEquiv.apply_symm_apply,
    Submodule.coe_prodEquivOfIsCompl']
  exact (ch14Cotangent_split J η).symm

open scoped ContDiff Manifold BigOperators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

private def ch14OneIso : Ch14ComplexCovector E ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)

private theorem ch14OneIso_eval (η : Ch14ComplexCovector E) (u : E) :
    ch14OneIso η ![u] = η u := rfl

private theorem ch14OneIso_symm_eval (a : E [⋀^Fin 1]→L[ℝ] ℂ) (u : E) :
    ch14OneIso.symm a u = a ![u] := by
  exact congrArg (fun F : E [⋀^Fin 1]→L[ℝ] ℂ => F ![u]) (ch14OneIso.apply_symm_apply a)

/-- Degree-one bridge to the existing all-degrees type condition. -/
theorem ch14_bidegree_one_iff_cotangentType (J : AlmostComplexStructure E M)
    (r s : ℕ) (hrs : r+s=1) (α : ComplexForm E M 1) :
    ComplexForm.HasBidegree J r s α ↔
    ∀ p : M, ch14OneIso.symm (show E [⋀^Fin 1]→L[ℝ] ℂ from α p) ∈
      ch14CotangentType (show E →L[ℝ] E from J.endomorphism p) (Complex.I * ((r : ℂ)-(s : ℂ))) := by
  have hterm (p : M) (v : Fin 1 → TangentSpace 𝓘(ℝ,E) p) :
      (∑ j : Fin 1, α p (Function.update v j (J.endomorphism p (v j)))) =
        α p ![J.endomorphism p (v 0)] := by
    rw [Fin.sum_univ_one]
    congr 1
    funext i
    fin_cases i
    simp
  constructor
  · intro h p
    rw [ch14CotangentType_mem]
    intro u
    rw [ch14OneIso_symm_eval, ch14OneIso_symm_eval]
    exact (hterm p ![u]).symm.trans (h.2 p ![u])
  · intro h
    refine ⟨hrs, fun p v => ?_⟩
    have hh := (ch14CotangentType_mem _ _ _).mp (h p) (v 0)
    rw [ch14OneIso_symm_eval, ch14OneIso_symm_eval] at hh
    have hv : ![v 0] = v := by
      funext i
      fin_cases i
      rfl
    rw [hterm, ← hv]
    exact hh

/-- The (1,0) summand of an arbitrary one-form, via its actual covectors. -/
def ch14OneTen (J : AlmostComplexStructure E M) (a : ComplexForm E M 1) :
    ComplexForm E M 1 :=
  fun p => ch14OneIso (E := E) (ch14CotangentTen (show E →L[ℝ] E from J.endomorphism p)
    (ch14OneIso.symm (show E [⋀^Fin 1]→L[ℝ] ℂ from a p)))

/-- The (0,1) summand of an arbitrary one-form. -/
def ch14OneZeroOne (J : AlmostComplexStructure E M) (a : ComplexForm E M 1) :
    ComplexForm E M 1 :=
  fun p => ch14OneIso (E := E) (ch14CotangentZeroOne (show E →L[ℝ] E from J.endomorphism p)
    (ch14OneIso.symm (show E [⋀^Fin 1]→L[ℝ] ℂ from a p)))

theorem ch14OneTen_bidegree (J : AlmostComplexStructure E M) (a : ComplexForm E M 1) :
    ComplexForm.HasBidegree J 1 0 (ch14OneTen J a) := by
  rw [ch14_bidegree_one_iff_cotangentType J 1 0 (by omega)]
  intro p
  let A : E [⋀^Fin 1]→L[ℝ] ℂ := a p
  let L : E →L[ℝ] E := J.endomorphism p
  change (ch14OneIso (E := E)).symm
    ((ch14OneIso (E := E)) (ch14CotangentTen L ((ch14OneIso (E := E)).symm A))) ∈
    ch14CotangentType L (Complex.I * (((1 : ℕ) : ℂ)-((0 : ℕ) : ℂ)))
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero, mul_one]
  exact ch14CotangentTen_mem L (J.square_neg p) (ch14OneIso.symm A)

theorem ch14OneZeroOne_bidegree (J : AlmostComplexStructure E M) (a : ComplexForm E M 1) :
    ComplexForm.HasBidegree J 0 1 (ch14OneZeroOne J a) := by
  rw [ch14_bidegree_one_iff_cotangentType J 0 1 (by omega)]
  intro p
  let A : E [⋀^Fin 1]→L[ℝ] ℂ := a p
  let L : E →L[ℝ] E := J.endomorphism p
  change (ch14OneIso (E := E)).symm
    ((ch14OneIso (E := E)) (ch14CotangentZeroOne L ((ch14OneIso (E := E)).symm A))) ∈
    ch14CotangentType L (Complex.I * (((0 : ℕ) : ℂ)-((1 : ℕ) : ℂ)))
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub, mul_neg, mul_one]
  exact ch14CotangentZeroOne_mem L (J.square_neg p) (ch14OneIso.symm A)

theorem ch14One_split (J : AlmostComplexStructure E M) (a : ComplexForm E M 1) :
    ch14OneZeroOne J a + ch14OneTen J a = a := by
  funext p
  let A : E [⋀^Fin 1]→L[ℝ] ℂ := a p
  let L : E →L[ℝ] E := J.endomorphism p
  change ch14OneIso (ch14CotangentZeroOne L (ch14OneIso.symm A)) +
    ch14OneIso (ch14CotangentTen L (ch14OneIso.symm A)) = A
  rw [add_comm, ← map_add, ch14Cotangent_split, LinearIsometryEquiv.apply_symm_apply]

/-- On zero-forms the original component relations give d=∂+∂bar,
with the operators constructed from the actual atlas derivative. -/
theorem ch14_zeroForm_exteriorDerivative_splits (J : AlmostComplexStructure E M)
    (f : ComplexForm E M 0) :
    let d := ComplexForm.exteriorDerivative f
    IsDel (r := 0) (s := 0) J f (ch14OneTen J d) ∧
    IsDelBar (r := 0) (s := 0) J f (ch14OneZeroOne J d) ∧
    d = ch14OneTen J d + ch14OneZeroOne J d := by
  dsimp only
  let d := ComplexForm.exteriorDerivative f
  let c : Fin 2 → ComplexForm E M 1 := ![ch14OneZeroOne J d,ch14OneTen J d]
  have htype (j : Fin 2) : ComplexForm.HasBidegree J j.val (1-j.val) (c j) := by
    fin_cases j
    · exact ch14OneZeroOne_bidegree J d
    · exact ch14OneTen_bidegree J d
  have hs : (∑ j, c j) = d := by
    rw [Fin.sum_univ_two]
    exact ch14One_split J d
  refine ⟨⟨c,htype,hs,rfl⟩,⟨c,htype,hs,rfl⟩,?_⟩
  exact (ch14One_split J d).symm.trans (add_comm _ _)

#print axioms ch14_bidegree_one_iff_cotangentType
#print axioms ch14OneTen_bidegree
#print axioms ch14OneZeroOne_bidegree
#print axioms ch14_zeroForm_exteriorDerivative_splits
#print axioms ch14CotangentSplitting
#print axioms ch14CotangentSplitting_apply
#print axioms ch14CotangentType_mem
#print axioms ch14CotangentTen_apply
#print axioms ch14CotangentZeroOne_apply
#print axioms ch14Cotangent_isCompl
end CannasHarness.Smooth
