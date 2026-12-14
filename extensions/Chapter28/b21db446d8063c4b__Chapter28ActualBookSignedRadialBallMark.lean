import CannasHarness.Chapter28ActualBookExplicitVertexRadius
import CannasHarness.Chapter28ActualBookVertexMarkFromSameGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookExplicitVertexRadius
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookVertexMarkFromSameGerm

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "m" => actualBookPrimitiveOutwardVector
local notation "e" => actualBookIntegralEdgeCovector
local notation "radius" => actualBookVertexBallRadius

/-- A radial cone on the exact carrier: vectors are admitted only
when a genuine positive step of them lands in this very set. -/
def ActualBookLiteralSignedRadialCone (bookQ : Set V) (q : V) (B : Basis K ℤ Z) : Prop :=
  ∀ d : V, (∃ t : ℝ, 0 < t ∧ q + t • d ∈ bookQ) ↔ ∀ i : K, d (m B i) ≤ 0

/-- Equality of the literal radial cone supplies the actual edge
endpoints and global signed supports. From these, one uniform
explicit positive radius produces the actual local model. -/
theorem actualBookVertexBall_fromLiteralSignedRadial {bookQ : Set V}
    (hQ : Convex ℝ bookQ) (q : V) (hq : q ∈ bookQ)
    (B : Basis K ℤ Z) (hCone : ActualBookLiteralSignedRadialCone bookQ q B) :
    ∃ len : K → ℝ, (∀ i, 0 < len i ∧ q + len i • e B i ∈ bookQ) ∧
      0 < radius B len ∧ ∀ x ∈ Metric.ball q (radius B len),
        x ∈ bookQ ↔ ∀ i, x (m B i) ≤ q (m B i) := by
  have hRay (i : K) : ∃ t : ℝ, 0 < t ∧ q + t • e B i ∈ bookQ := by
    apply (hCone (e B i)).mpr
    intro j
    change e B i (actualIntegerVectorCast (actualIntegerOutwardBasis B j)) ≤ 0
    rw [actualBookIntegralEdge_outward_pairing]
    by_cases h : i = j <;> simp [h]
  classical
  choose len hLen hEnds using hRay
  have hSupport (x : V) (hx : x ∈ bookQ) (i : K) : x (m B i) ≤ q (m B i) := by
    have h : q + (1:ℝ) • (x-q) = x := by rw [one_smul,add_comm q (x-q),sub_add_cancel]
    have hh := (hCone (x-q)).mp ⟨1,one_pos,h.symm ▸ hx⟩ i
    exact sub_nonpos.mp hh
  exact ⟨len,fun i ↦ ⟨hLen i,hEnds i⟩,
    actualBookVertexBall_of_edges_and_support hQ B len hLen q hq hEnds hSupport⟩

/-- The open coordinate germ is precisely the image of the actual
covector ball, centered at the coordinate representation of the same
q. No equality with a separately parametrized polytope is assumed. -/
theorem actualBookCoordinateGerm_fromLiteralSignedRadial {bookQ : Set V}
    (hQ : Convex ℝ bookQ) (q : V) (hq : q ∈ bookQ)
    (B : Basis K ℤ Z) (hCone : ActualBookLiteralSignedRadialCone bookQ q B) :
    ∃ U : Set R, IsOpen U ∧ actualBookMomentCoordinates n q ∈ U ∧
      ∀ z ∈ U, z ∈ (actualBookMomentCoordinates n) '' bookQ ↔ ∀ i : K,
        actualIntegerRealDot (actualIntegerOutwardBasis B i) z ≤
          actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualBookMomentCoordinates n q) := by
  obtain ⟨len,_,hr,hLocal⟩ := actualBookVertexBall_fromLiteralSignedRadial hQ q hq B hCone
  let c := actualBookMomentCoordinates n
  refine ⟨c '' Metric.ball q (radius B len),
    c.toHomeomorph.isOpenMap _ Metric.isOpen_ball,⟨q,Metric.mem_ball_self hr,rfl⟩,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hz
  have himage : c x ∈ c '' bookQ ↔ x ∈ bookQ := by
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact c.injective hxy ▸ hy
    · intro h
      exact ⟨x,h,rfl⟩
  change (c x ∈ c '' bookQ) ↔ _
  rw [himage,hLocal x hx]
  apply forall_congr'
  intro i
  have hx' := actualBookMomentCoordinates_integer_read x (actualIntegerOutwardBasis B i)
  have hq' := actualBookMomentCoordinates_integer_read q (actualIntegerOutwardBasis B i)
  change x (m B i) ≤ q (m B i) ↔
    actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualBookMomentCoordinates n x) ≤
      actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualBookMomentCoordinates n q)
  rw [hx',hq']
  rfl

theorem actualBookVertexMark_fromLiteralSignedRadial {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (hQ : Convex ℝ bookQ)
    (q : V) (hq : q ∈ bookQ) (B : Basis K ℤ Z)
    (hCone : ActualBookLiteralSignedRadialCone bookQ q B) :
    ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q := by
  obtain ⟨len,_,hr,hBall⟩ := actualBookVertexBall_fromLiteralSignedRadial hQ q hq B hCone
  exact actualBookVertexMark_of_sameQ_germ A q hq B (Metric.ball q (radius B len))
    Metric.isOpen_ball (Metric.mem_ball_self hr) hBall

#print axioms actualBookVertexBall_fromLiteralSignedRadial
#print axioms actualBookCoordinateGerm_fromLiteralSignedRadial
#print axioms actualBookVertexMark_fromLiteralSignedRadial
end CannasHarness.Chapter28ActualBookSignedRadialBallMark
