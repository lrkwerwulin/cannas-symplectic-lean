import CannasHarness.CodexAIGCDelzant
import Mathlib.LinearAlgebra.StdBasis

/-!
# Cannas §28.3, printed p. 180: the Delzant lattice projection

The columns are the actual primitive facet normals in the existing
presentation. A unimodular collection at one vertex supplies an explicit
integral splitting. Extension along the standard real basis also gives
a real splitting. Deriving the vertex-normal basis from the tangent-edge
description is a separate geometric lemma, not assumed by the checker.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace CannasHarness.Delzant

variable {d n : ℕ}

/-- The linear map with given finite columns. -/
def ch28ColumnMap {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (v : Fin d → V) : (Fin d → R) →ₗ[R] V where
  toFun t := ∑ i, t i • v i
  map_add' t s := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem ch28ColumnMap_basisFun {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (v : Fin d → V) (j : Fin d) :
    ch28ColumnMap (R := R) v (Pi.basisFun R (Fin d) j) = v j := by
  rw [Pi.basisFun_apply]
  change (∑ i, (Pi.single j (1 : R) : Fin d → R) i • v i) = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- The primal lattice map taking each standard coordinate to the corresponding
integer facet normal. -/
abbrev ch28LatticeProjection (v : Fin d → Fin n → ℤ) :=
  ch28ColumnMap (R := ℤ) v

/-- The same columns after extension of scalars to the real coordinates. -/
abbrev ch28RealProjection (v : Fin d → Fin n → ℤ) :=
  ch28ColumnMap (R := ℝ) (fun i j ↦ (v i j : ℝ))

/-- Coercion of coordinate vectors from the period lattice to the real space. -/
def ch28CastVector {m : ℕ} (u : Fin m → ℤ) : Fin m → ℝ := fun j ↦ (u j : ℝ)

@[simp] theorem ch28RealProjection_cast (v : Fin d → Fin n → ℤ) (t : Fin d → ℤ) :
    ch28RealProjection v (ch28CastVector t) = ch28CastVector (ch28LatticeProjection v t) := by
  ext j
  change (∑ i, (t i : ℝ) • (fun k ↦ (v i k : ℝ))) j =
    (((∑ i, t i • v i) j : ℤ) : ℝ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]

/-- Pick the standard-coordinate lift at each of the selected facets. -/
def ch28LatticeSection (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin d → ℤ) :=
  b.constr ℤ (fun i ↦ Pi.basisFun ℤ (Fin d) (face i))

theorem ch28LatticeProjection_comp_section (v : Fin d → Fin n → ℤ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) :
    (ch28LatticeProjection v).comp (ch28LatticeSection face b) = LinearMap.id := by
  apply b.ext
  intro i
  simp only [LinearMap.comp_apply, ch28LatticeSection, Module.Basis.constr_basis,
    ch28ColumnMap_basisFun, LinearMap.id_apply, hb i]

/-- Extend the integral right inverse through its coordinates on the
standard basis. -/
def ch28RealSection (s : (Fin n → ℤ) →ₗ[ℤ] (Fin d → ℤ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).constr ℝ
    (fun i ↦ ch28CastVector (s (Pi.basisFun ℤ (Fin n) i)))

private theorem ch28CastVector_basisFun (j : Fin n) :
    ch28CastVector (Pi.basisFun ℤ (Fin n) j) = Pi.basisFun ℝ (Fin n) j := by
  ext i
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  by_cases h : i = j
  · subst i
    simp [ch28CastVector]
  · simp [ch28CastVector, Pi.single_eq_of_ne h]

theorem ch28RealProjection_comp_section (v : Fin d → Fin n → ℤ)
    (s : (Fin n → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (hs : (ch28LatticeProjection v).comp s = LinearMap.id) :
    (ch28RealProjection v).comp (ch28RealSection s) = LinearMap.id := by
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  rw [LinearMap.comp_apply, ch28RealSection, Module.Basis.constr_basis,
    ch28RealProjection_cast]
  have hi := LinearMap.congr_fun hs (Pi.basisFun ℤ (Fin n) i)
  change ch28LatticeProjection v (s (Pi.basisFun ℤ (Fin n) i)) =
    Pi.basisFun ℤ (Fin n) i at hi
  rw [hi, ch28CastVector_basisFun, LinearMap.id_apply]

/-- One vertex with a unimodular choice of incident facet normals.  The
faces are from the same list as the half-space and torus constructions. -/
def Ch28VertexNormalBasis (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Prop :=
  ∃ p ∈ (halfspacePolytope v bounds).extremePoints ℝ,
    ∃ (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
      (∀ i, dualProjection v p (face i) = bounds (face i)) ∧
      (∀ i, v (face i) = b i)

/-- The first Claim: the integral facet-normal map is onto the lattice and
the real map is onto the real space, as soon as one vertex provides the
stated unimodular normals.  Both right inverses are explicit above. -/
theorem ch28Projection_surjective_of_vertex (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (h : Ch28VertexNormalBasis v bounds) :
    Function.Surjective (ch28LatticeProjection v) ∧ Function.Surjective (ch28RealProjection v) := by
  obtain ⟨_, _, face, b, _, hb⟩ := h
  let s := ch28LatticeSection face b
  have hs := ch28LatticeProjection_comp_section v face b hb
  have hr := ch28RealProjection_comp_section v s hs
  exact ⟨fun y ↦ ⟨s y, LinearMap.congr_fun hs y⟩,
    fun y ↦ ⟨ch28RealSection s y, LinearMap.congr_fun hr y⟩⟩

end CannasHarness.Delzant
