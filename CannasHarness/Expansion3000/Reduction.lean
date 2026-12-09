import CannasHarness.Expansion3000.Orthogonal
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false

noncomputable section

namespace CannasHarness.Linear

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Bilinear descent is a reusable interface for the construction in Lemma 23.3. -/
def quotientForm (B : LinearMap.BilinForm ℝ V) (N : Submodule ℝ V)
    (hleft : N ≤ LinearMap.ker B) (hright : N ≤ LinearMap.ker B.flip) :
    LinearMap.BilinForm ℝ (V ⧸ N) := B.liftQ₂ N N hleft hright

@[simp] theorem quotientForm_mk (B : LinearMap.BilinForm ℝ V) (N : Submodule ℝ V)
    (hleft : N ≤ LinearMap.ker B) (hright : N ≤ LinearMap.ker B.flip) (x y : V) :
    quotientForm B N hleft hright (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      B x y := rfl

theorem quotientForm_unique (B : LinearMap.BilinForm ℝ V) (N : Submodule ℝ V)
    (hleft : N ≤ LinearMap.ker B) (hright : N ≤ LinearMap.ker B.flip)
    (C : LinearMap.BilinForm ℝ (V ⧸ N))
    (hC : ∀ x y, C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y) :
    C = quotientForm B N hleft hright := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  refine Submodule.Quotient.induction_on N x ?_
  intro x
  refine Submodule.Quotient.induction_on N y ?_
  intro y
  exact hC x y

theorem quotientForm_skew (B : LinearMap.BilinForm ℝ V) (N : Submodule ℝ V)
    (hleft : N ≤ LinearMap.ker B) (hright : N ≤ LinearMap.ker B.flip)
    (hskew : ∀ x y, B x y = -B y x) :
    ∀ x y, quotientForm B N hleft hright x y = -quotientForm B N hleft hright y x := by
  intro x y
  refine Submodule.Quotient.induction_on N x ?_
  intro x
  refine Submodule.Quotient.induction_on N y ?_
  intro y
  exact hskew x y

theorem quotientForm_isAlt (B : LinearMap.BilinForm ℝ V) (N : Submodule ℝ V)
    (hleft : N ≤ LinearMap.ker B) (hright : N ≤ LinearMap.ker B.flip)
    (hskew : ∀ x y, B x y = -B y x) : (quotientForm B N hleft hright).IsAlt :=
  skew_isAlt (quotientForm_skew B N hleft hright hskew)

theorem quotientForm_nondegenerate (B : LinearMap.BilinForm ℝ V) (N : Submodule ℝ V)
    (hleft : N ≤ LinearMap.ker B) (hright : N ≤ LinearMap.ker B.flip)
    (hskew : ∀ x y, B x y = -B y x) (hN : N = LinearMap.ker B) :
    (quotientForm B N hleft hright).Nondegenerate := by
  have hsep : ∀ x : V ⧸ N, (∀ y, quotientForm B N hleft hright x y = 0) → x = 0 := by
    intro x
    refine Submodule.Quotient.induction_on N x ?_
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    rw [hN, LinearMap.mem_ker]
    ext y
    exact hx (Submodule.Quotient.mk y)
  refine ⟨hsep, ?_⟩
  intro y hy
  apply hsep y
  intro x
  rw [quotientForm_skew B N hleft hright hskew, hy x, neg_zero]

theorem quotientForm_eq_zero_iff (B : LinearMap.BilinForm ℝ V) (N : Submodule ℝ V)
    (hleft : N ≤ LinearMap.ker B) (hright : N ≤ LinearMap.ker B.flip) :
    quotientForm B N hleft hright = 0 ↔ B = 0 := by
  constructor
  · intro h
    ext x y
    have := congrArg (fun C : LinearMap.BilinForm ℝ (V ⧸ N) =>
      C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) h
    exact this
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    refine Submodule.Quotient.induction_on N x ?_
    intro x
    refine Submodule.Quotient.induction_on N y ?_
    intro y
    simp [h]

variable (Ω : LinearMap.BilinForm ℝ V) (I : Submodule ℝ V)

/-- `I` viewed inside `IΩ`; under isotropy this is linearly equivalent to `I`. -/
def reductionSubmodule : Submodule ℝ (orthogonal Ω I) := I.comap (orthogonal Ω I).subtype

/-- The underlying quotient of Lemma 23.3. -/
abbrev ReducedSpace := (orthogonal Ω I) ⧸ reductionSubmodule Ω I

@[simp] theorem mem_reductionSubmodule (x : orthogonal Ω I) :
    x ∈ reductionSubmodule Ω I ↔ (x : V) ∈ I := Iff.rfl

noncomputable def reductionSubmoduleEquiv (hI : IsIsotropic Ω I) :
    reductionSubmodule Ω I ≃ₗ[ℝ] I := Submodule.comapSubtypeEquivOfLe hI

@[simp] theorem reductionSubmoduleEquiv_apply (hI : IsIsotropic Ω I)
    (x : reductionSubmodule Ω I) : (reductionSubmoduleEquiv Ω I hI x : V) = x := rfl

/-- The quotient projection is the actual linear quotient map. -/
def reductionMk : orthogonal Ω I →ₗ[ℝ] ReducedSpace Ω I := (reductionSubmodule Ω I).mkQ

@[simp] theorem reductionMk_eq_zero (x : orthogonal Ω I) :
    reductionMk Ω I x = 0 ↔ (x : V) ∈ I := by
  exact Submodule.Quotient.mk_eq_zero (reductionSubmodule Ω I)

theorem reductionMk_surjective : Function.Surjective (reductionMk Ω I) :=
  Submodule.Quotient.mk_surjective _

@[simp] theorem ker_reductionMk : LinearMap.ker (reductionMk Ω I) = reductionSubmodule Ω I :=
  Submodule.ker_mkQ _

theorem reductionMk_eq_iff (x y : orthogonal Ω I) :
    reductionMk Ω I x = reductionMk Ω I y ↔ (x : V) - y ∈ I := by
  rw [← sub_eq_zero, ← map_sub, reductionMk_eq_zero]
  rfl

theorem reductionMk_add_isotropic (hI : IsIsotropic Ω I) (x : orthogonal Ω I) (i : I) :
    reductionMk Ω I (x + ⟨i, hI i.property⟩) = reductionMk Ω I x := by
  have hi : reductionMk Ω I (⟨i, hI i.property⟩ : orthogonal Ω I) = 0 :=
    (reductionMk_eq_zero Ω I _).mpr i.property
  rw [map_add, hi, add_zero]

theorem reductionSubmodule_le_ker (hskew : ∀ x y, Ω x y = -Ω y x) :
    reductionSubmodule Ω I ≤ LinearMap.ker (Ω.restrict (orthogonal Ω I)) := by
  intro x hx
  rw [LinearMap.mem_ker]
  ext y
  exact (pairing_zero_comm hskew).mpr (y.property x hx)

theorem reductionSubmodule_le_flip_ker :
    reductionSubmodule Ω I ≤ LinearMap.ker (Ω.restrict (orthogonal Ω I)).flip := by
  intro x hx
  rw [LinearMap.mem_ker]
  ext y
  exact y.property x hx

/-- The descended form is determined on quotient representatives by the ambient form. -/
def reductionForm (hskew : ∀ x y, Ω x y = -Ω y x) : LinearMap.BilinForm ℝ (ReducedSpace Ω I) :=
  quotientForm (Ω.restrict (orthogonal Ω I)) (reductionSubmodule Ω I)
    (reductionSubmodule_le_ker Ω I hskew) (reductionSubmodule_le_flip_ker Ω I)

@[simp] theorem reductionForm_mk (hskew : ∀ x y, Ω x y = -Ω y x)
    (x y : orthogonal Ω I) :
    reductionForm Ω I hskew (reductionMk Ω I x) (reductionMk Ω I y) = Ω x y := rfl

theorem reductionForm_skew (hskew : ∀ x y, Ω x y = -Ω y x) :
    ∀ x y, reductionForm Ω I hskew x y = -reductionForm Ω I hskew y x := by
  exact quotientForm_skew _ _ _ _ (fun x y => hskew x y)

theorem reductionForm_isAlt (hskew : ∀ x y, Ω x y = -Ω y x) :
    (reductionForm Ω I hskew).IsAlt := skew_isAlt (reductionForm_skew Ω I hskew)

theorem reductionForm_unique (hskew : ∀ x y, Ω x y = -Ω y x)
    (C : LinearMap.BilinForm ℝ (ReducedSpace Ω I))
    (hC : ∀ x y : orthogonal Ω I, C (reductionMk Ω I x) (reductionMk Ω I y) = Ω x y) :
    C = reductionForm Ω I hskew := by
  exact quotientForm_unique _ _ _ _ C hC

theorem reductionForm_well_defined (hskew : ∀ x y, Ω x y = -Ω y x)
    {x x' y y' : orthogonal Ω I}
    (hx : reductionMk Ω I x = reductionMk Ω I x')
    (hy : reductionMk Ω I y = reductionMk Ω I y') : Ω x y = Ω x' y' := by
  rw [← reductionForm_mk Ω I hskew, hx, hy, reductionForm_mk]

/-- Every linear map annihilating `I` descends uniquely through the reduction projection. -/
def reductionLift {E : Type v} [AddCommGroup E] [Module ℝ E]
    (f : orthogonal Ω I →ₗ[ℝ] E)
    (hf : ∀ x : orthogonal Ω I, (x : V) ∈ I → f x = 0) : ReducedSpace Ω I →ₗ[ℝ] E :=
  (reductionSubmodule Ω I).liftQ f (fun x hx => hf x hx)

@[simp] theorem reductionLift_mk {E : Type v} [AddCommGroup E] [Module ℝ E]
    (f : orthogonal Ω I →ₗ[ℝ] E)
    (hf : ∀ x : orthogonal Ω I, (x : V) ∈ I → f x = 0) (x : orthogonal Ω I) :
    reductionLift Ω I f hf (reductionMk Ω I x) = f x := rfl

theorem reductionLift_comp {E : Type v} [AddCommGroup E] [Module ℝ E]
    (f : orthogonal Ω I →ₗ[ℝ] E)
    (hf : ∀ x : orthogonal Ω I, (x : V) ∈ I → f x = 0) :
    (reductionLift Ω I f hf).comp (reductionMk Ω I) = f := by
  ext x
  rfl

theorem reductionLift_unique {E : Type v} [AddCommGroup E] [Module ℝ E]
    (f : orthogonal Ω I →ₗ[ℝ] E)
    (hf : ∀ x : orthogonal Ω I, (x : V) ∈ I → f x = 0)
    (g : ReducedSpace Ω I →ₗ[ℝ] E) (hg : g.comp (reductionMk Ω I) = f) :
    g = reductionLift Ω I f hf := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := reductionMk_surjective Ω I x
  exact LinearMap.congr_fun hg x

/-- A subspace of the ambient vector space induces a subspace in the reduction. -/
def reducedSubspace (L : Submodule ℝ V) : Submodule ℝ (ReducedSpace Ω I) :=
  (L.comap (orthogonal Ω I).subtype).map (reductionMk Ω I)

theorem mem_reducedSubspace (L : Submodule ℝ V) (q : ReducedSpace Ω I) :
    q ∈ reducedSubspace Ω I L ↔
      ∃ x : orthogonal Ω I, (x : V) ∈ L ∧ reductionMk Ω I x = q := Iff.rfl

theorem reductionMk_mem_reducedSubspace (L : Submodule ℝ V)
    (x : orthogonal Ω I) (hx : (x : V) ∈ L) : reductionMk Ω I x ∈ reducedSubspace Ω I L :=
  ⟨x, hx, rfl⟩

theorem reducedSubspace_mono {L K : Submodule ℝ V} (hLK : L ≤ K) :
    reducedSubspace Ω I L ≤ reducedSubspace Ω I K := by
  rintro q ⟨x, hx, rfl⟩
  exact ⟨x, hLK hx, rfl⟩

theorem reducedSubspace_isIsotropic (hskew : ∀ x y, Ω x y = -Ω y x)
    {L : Submodule ℝ V} (hL : IsIsotropic Ω L) :
    IsIsotropic (reductionForm Ω I hskew) (reducedSubspace Ω I L) := by
  rintro q ⟨x, hx, rfl⟩ r ⟨y, hy, rfl⟩
  exact hL hx y hy

theorem reducedSubspace_isIsotropic_iff (hskew : ∀ x y, Ω x y = -Ω y x)
    {L : Submodule ℝ V} (hL : L ≤ orthogonal Ω I) :
    IsIsotropic (reductionForm Ω I hskew) (reducedSubspace Ω I L) ↔ IsIsotropic Ω L := by
  constructor
  · intro h x hx y hy
    exact h (reductionMk_mem_reducedSubspace Ω I L ⟨x, hL hx⟩ hx)
      (reductionMk Ω I ⟨y, hL hy⟩)
      (reductionMk_mem_reducedSubspace Ω I L ⟨y, hL hy⟩ hy)
  · exact reducedSubspace_isIsotropic Ω I hskew

theorem reducedSubspace_orthogonal (hskew : ∀ x y, Ω x y = -Ω y x)
    (L : Submodule ℝ V) (hL : L ≤ orthogonal Ω I) :
    orthogonal (reductionForm Ω I hskew) (reducedSubspace Ω I L) =
      reducedSubspace Ω I (orthogonal Ω L) := by
  ext q
  obtain ⟨x, rfl⟩ := reductionMk_surjective Ω I q
  constructor
  · intro hx
    refine ⟨x, ?_, rfl⟩
    intro y hy
    exact hx (reductionMk Ω I ⟨y, hL hy⟩)
      (reductionMk_mem_reducedSubspace Ω I L ⟨y, hL hy⟩ hy)
  · rintro ⟨z, hz, hzx⟩ q ⟨y, hy, rfl⟩
    rw [← hzx]
    exact hz y hy

section FiniteDimensional
variable [FiniteDimensional ℝ V]

theorem ker_restrict_orthogonal (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) :
    LinearMap.ker (Ω.restrict (orthogonal Ω I)) = reductionSubmodule Ω I := by
  apply le_antisymm
  · intro x hx
    have hx' : (x : V) ∈ orthogonal Ω (orthogonal Ω I) := by
      intro y hy
      exact congrArg (fun f : Module.Dual ℝ (orthogonal Ω I) => f ⟨y, hy⟩) hx
    change (x : V) ∈ I
    rwa [double_orthogonal hskew hbij] at hx'
  · exact reductionSubmodule_le_ker Ω I hskew

/-- The nondegeneracy assertion of Lemma 23.3. -/
theorem reductionForm_nondegenerate (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) : (reductionForm Ω I hskew).Nondegenerate := by
  exact quotientForm_nondegenerate _ _ _ _ (fun x y => hskew x y)
    (ker_restrict_orthogonal Ω I hskew hbij).symm

theorem reductionForm_bijective (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) : Function.Bijective (reductionForm Ω I hskew) := by
  exact (nondegenerate_iff_bijective (reductionForm_skew Ω I hskew)).mp
    (reductionForm_nondegenerate Ω I hskew hbij)

theorem reductionSubmodule_finrank (hI : IsIsotropic Ω I) :
    Module.finrank ℝ (reductionSubmodule Ω I) = Module.finrank ℝ I :=
  (reductionSubmoduleEquiv Ω I hI).finrank_eq

theorem finrank_reduction_add_twice (hbij : Function.Bijective Ω) (hI : IsIsotropic Ω I) :
    Module.finrank ℝ (ReducedSpace Ω I) + 2 * Module.finrank ℝ I = Module.finrank ℝ V := by
  have hquot := (reductionSubmodule Ω I).finrank_quotient_add_finrank
  rw [reductionSubmodule_finrank Ω I hI] at hquot
  have horth := finrank_add_finrank_orthogonal hbij I
  change Module.finrank ℝ (ReducedSpace Ω I) + Module.finrank ℝ I =
    Module.finrank ℝ (orthogonal Ω I) at hquot
  omega

theorem finrank_reduction (hbij : Function.Bijective Ω) (hI : IsIsotropic Ω I) :
    Module.finrank ℝ (ReducedSpace Ω I) = Module.finrank ℝ V - 2 * Module.finrank ℝ I := by
  have h := finrank_reduction_add_twice Ω I hbij hI
  omega

theorem finrank_reduction_le (hbij : Function.Bijective Ω) (hI : IsIsotropic Ω I) :
    Module.finrank ℝ (ReducedSpace Ω I) ≤ Module.finrank ℝ V := by
  have h := finrank_reduction_add_twice Ω I hbij hI
  omega

theorem finrank_reduction_eq_zero_iff (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) (hI : IsIsotropic Ω I) :
    Module.finrank ℝ (ReducedSpace Ω I) = 0 ↔ IsLagrangian Ω I := by
  rw [isLagrangian_iff_isIsotropic_finrank hskew hbij]
  have h := finrank_reduction_add_twice Ω I hbij hI
  constructor
  · intro hz
    exact ⟨hI, by omega⟩
  · rintro ⟨_, hdim⟩
    omega

/-- Lemma 23.3, with the quotient subspace explicitly identified with the given isotropic `I`. -/
theorem exists_canonical_reduction_form (hskew : ∀ x y, Ω x y = -Ω y x)
    (hbij : Function.Bijective Ω) (hI : IsIsotropic Ω I) :
    Nonempty (reductionSubmodule Ω I ≃ₗ[ℝ] I) ∧
    ∃ B : LinearMap.BilinForm ℝ (ReducedSpace Ω I),
      B.IsAlt ∧ B.Nondegenerate ∧
      ∀ x y : orthogonal Ω I, B (reductionMk Ω I x) (reductionMk Ω I y) = Ω x y := by
  refine ⟨⟨reductionSubmoduleEquiv Ω I hI⟩, reductionForm Ω I hskew,
    reductionForm_isAlt Ω I hskew, reductionForm_nondegenerate Ω I hskew hbij, ?_⟩
  intro x y
  rfl

end FiniteDimensional
end CannasHarness.Linear
