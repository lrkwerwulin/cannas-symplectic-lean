import CannasHarness.CodexAIGCChapter30NativeWeightPlaneBasis
import Mathlib.Analysis.InnerProductSpace.Orientation

/-! True orientation correction for the literal ordered real blocks.
One reflected imaginary vector changes both the ambient orientation
and the sign of that block, not the underlying circle action. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace Classical
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {a : NativeCircleAction E M} {p : M} {n : ℕ}

namespace NativeSignedWeightBasis

variable (B : NativeSignedWeightBasis a p n)

/-- Negate the imaginary axis in exactly one block. -/
def reflectedBasis (j : Fin n) : Basis (Fin n × Fin 2) ℝ E :=
  B.basis.toBasis.unitsSMul (Function.update 1 (j,1) (-1))

theorem reflectedBasis_apply (j : Fin n) (i : Fin n × Fin 2) :
    B.reflectedBasis j i = if i = (j,1) then -(B.basis i) else B.basis i := by
  by_cases h : i = (j,1)
  · subst i
    simp [reflectedBasis,Basis.unitsSMul_apply]
  · simp [reflectedBasis,Basis.unitsSMul_apply,h]

theorem reflectedBasis_orthonormal (j : Fin n) :
    Orthonormal ℝ (B.reflectedBasis j) := by
  apply B.basis.orthonormal.orthonormal_of_forall_eq_or_eq_neg
  intro i
  rw [B.reflectedBasis_apply j i]
  split_ifs <;> simp

def reflectImaginary (j : Fin n) : NativeSignedWeightBasis a p n := by
  let b := (B.reflectedBasis j).toOrthonormalBasis (B.reflectedBasis_orthonormal j)
  let w := Function.update B.weights j (-(B.weights j))
  have h (i : Fin n × Fin 2) :
      b i = if i = (j,1) then -(B.basis i) else B.basis i := by
    rw [show b i = B.reflectedBasis j i from congrFun (Basis.coe_toOrthonormalBasis _ _) i,
      B.reflectedBasis_apply]
  have hx (i : Fin n) : b (i,0) = B.basis (i,0) := by
    rw [h]
    exact if_neg (by simp)
  refine ⟨b,w,?_,?_,?_⟩
  · intro i
    by_cases hi : i = j
    · subst i; simp [w,B.nonzero]
    · simp [w,Function.update_of_ne hi,B.nonzero]
  · intro i
    rw [hx,h,B.real_generator i]
    by_cases hi : i = j
    · subst i
      simp [w]
    · have hh : (i, (1 : Fin 2)) ≠ (j,1) := fun hh => hi (Prod.mk.inj hh).1
      simp [w,Function.update_of_ne hi,hh]
  · intro i
    rw [hx,h]
    by_cases hi : i = j
    · subst i
      simp [w,B.imag_generator]
    · have hh : (i, (1 : Fin 2)) ≠ (j,1) := fun hh => hi (Prod.mk.inj hh).1
      simp [w,Function.update_of_ne hi,hh,B.imag_generator]

theorem reflectImaginary_weights (j : Fin n) :
    (B.reflectImaginary j).weights = Function.update B.weights j (-(B.weights j)) := rfl

theorem reflectImaginary_orientation (j : Fin n) :
    (B.reflectImaginary j).basis.toBasis.orientation = -B.basis.toBasis.orientation := by
  change ((B.reflectedBasis j).toOrthonormalBasis
    (B.reflectedBasis_orthonormal j)).toBasis.orientation = _
  rw [Basis.toBasis_toOrthonormalBasis]
  exact Basis.orientation_neg_single B.basis.toBasis (j,1)

/-- Align the ordered block frame with the actual requested real
orientation, negating its one matching integer weight iff needed. -/
def orient (j : Fin n) (o : Orientation ℝ E (Fin n × Fin 2)) : NativeSignedWeightBasis a p n :=
  if B.basis.toBasis.orientation = o then B else B.reflectImaginary j

theorem orient_orientation (j : Fin n) (o : Orientation ℝ E (Fin n × Fin 2)) :
    (B.orient j o).basis.toBasis.orientation = o := by
  unfold orient
  split_ifs with h
  · exact h
  · rw [B.reflectImaginary_orientation]
    exact ((B.basis.toBasis.orientation_eq_or_eq_neg o).resolve_left (Ne.symm h)).symm

theorem orient_weights (j : Fin n) (o : Orientation ℝ E (Fin n × Fin 2)) :
    (B.orient j o).weights = if B.basis.toBasis.orientation = o then B.weights
      else Function.update B.weights j (-(B.weights j)) := by
  unfold orient
  split_ifs <;> rfl

end NativeSignedWeightBasis

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]

/-- Produce a true signed block basis matching any selected positive
reference frame of the same real dimension. -/
theorem exists_orientedNativeSignedWeightBasis
    (hp : p ∈ a.fixedLocus)
    (hi : ∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ)
    (j : Fin n) (b₀ : Basis (Fin n × Fin 2) ℝ E) :
    ∃ B : NativeSignedWeightBasis a p n, B.basis.toBasis.orientation = b₀.orientation := by
  obtain ⟨L,_,hOrth,hspan⟩ := nativeCircleTangentOrthogonalDecomposition hp hi hmetric
  have hL := circleRotationPlanes_span_finrank L hOrth
  rw [hspan,finrank_top] at hL
  have hd : Module.finrank ℝ E = n*2 := by rw [Module.finrank_eq_card_basis b₀,Fintype.card_prod]; simp
  have hn : n = L.length := by omega
  subst n
  let B := integerPlaneListBasis L hOrth hspan
  exact ⟨B.orient j b₀.orientation,B.orient_orientation j b₀.orientation⟩

end CannasHarness.Smooth.NativeCartanExcision
