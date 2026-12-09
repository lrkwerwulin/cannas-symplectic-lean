import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Linarith

/-! Cannas da Silva, existence in Theorem 28.2. Completeness of the actual
finitely many vertex-edge dual halfspaces follows from the tangent-cone
readout, without assuming a halfspace presentation at the outset. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real basis at every actual vertex. It is to be instantiated by the
real extension of the book's primitive integral edge basis. -/
abbrev VertexBasis (s : Set E) (n : ℕ) :=
  ∀ _ : ((convexHull ℝ s).extremePoints ℝ), Module.Basis (Fin n) ℝ E

/-- Dual inequalities of the actual chosen edge bases. -/
def allVertexHalfspaces {s : Set E} {n : ℕ} (b : VertexBasis s n) : Set E :=
  {x | ∀ p : ((convexHull ℝ s).extremePoints ℝ), ∀ i,
    0 ≤ (b p).repr (x - p.1) i}

/-- If actual edge rays have feasible inward steps, and the full
polytope lies in their nonnegative tangent-coordinate cones, the
intersection of the corresponding halfspaces is exactly the polytope.
The forward inclusion is the tangent-cone premise; separation and an
actual exposed vertex prove the converse. -/
theorem allVertexHalfspaces_eq_hull {s : Set E} (hs : s.Finite) (hsn : s.Nonempty) {n : ℕ}
    (b : VertexBasis s n)
    (step : ∀ p i, ∃ t : ℝ, 0 < t ∧ p.1 + t • b p i ∈ convexHull ℝ s)
    (inside : ∀ q ∈ convexHull ℝ s, ∀ p i, 0 ≤ (b p).repr (q-p.1) i) :
    allVertexHalfspaces b = convexHull ℝ s := by
  let P := convexHull ℝ s
  have hc : IsCompact P := hs.isCompact_convexHull ℝ
  have hconv : Convex ℝ P := convex_convexHull _ _
  apply Set.Subset.antisymm _ inside
  intro q hq
  by_contra hn
  obtain ⟨L,r,hr,hqr⟩ := geometric_hahn_banach_closed_point hconv hc.isClosed hn
  have hne : P.Nonempty := hsn.convexHull
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne L.continuous.continuousOn
  let F := {z ∈ P | ∀ w ∈ P, L w ≤ L z}
  have hf : IsExposed ℝ P F := fun _ ↦ ⟨L,rfl⟩
  obtain ⟨p,hp⟩ := (hf.isCompact hc).extremePoints_nonempty ⟨x,hx,hmax⟩
  let p' : P.extremePoints ℝ := ⟨p,hf.isExtreme.extremePoints_subset_extremePoints hp⟩
  have hb (i : Fin n) : L (b p' i) ≤ 0 := by
    obtain ⟨t,ht,hstep⟩ := step p' i
    have h := hp.1.2 (p + t • b p' i) hstep
    have h' : L p + t * L (b p' i) ≤ L p := by
      simpa [map_add,map_smul,smul_eq_mul] using h
    by_contra! hh
    linarith [mul_pos ht hh]
  let w := fun i ↦ (b p').repr (q-p) i
  have hw (i : Fin n) : 0 ≤ w i := hq p' i
  have hsum : ∑ i, w i • b p' i = q-p := (b p').sum_repr (q-p)
  have hTotal : L (q-p) ≤ 0 := by
    rw [← hsum,map_sum]
    exact Finset.sum_nonpos (fun i _ ↦ by
      simpa [smul_eq_mul] using (mul_nonpos_of_nonneg_of_nonpos (hw i) (hb i)))
  have hpL := hr p p'.property.1
  rw [map_sub] at hTotal
  linarith

end NativeDelzantVertexCone
