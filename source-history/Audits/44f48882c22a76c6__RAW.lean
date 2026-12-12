import CannasHarness.Chapter18ActualOriginalJointLevelLagrangian

/-! Independent original-scope audit. The smooth Hamiltonian fields
provided by the usual definition are compared with the unique vectors
constructed from the original differential and form. The whole
ambient manifold and true common level are unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular
namespace RawOriginalJointLevel
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IM" => 𝓘(ℝ,E)

/-- Printed hypothesis: arbitrary smooth pairwise commuting original
Hamiltonians, not just toric moments. In the genuine constructed
atlas, the actual tangent image is also the span of the originally
given Hamiltonian fields and its true defining kernel. -/
theorem raw_original_common_level_with_given_fields (w : SymplecticForm E M)
    (f : Fin n → M → ℝ) (c : Y) (X : Fin n → SmoothVectorField E M)
    (hX : ∀ i, IsHamiltonianVectorField w (f i) (X i))
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : M, (fun i => f i p) = c →
      Surjective (mfderiv IM IY (fun q : M => fun i => f i q) p))
    (hcomm : ∀ i j (p : M), Form.eval₂ w.form p ((X i).atPoint p) ((X j).atPoint p) = 0) :
    let Z := {p : M // (fun i => f i p) = c}
    ∃ A : ChartedSpace Y Z, letI := A
      ∃ (_ : IsManifold IY ∞ Z) (S : ClosedSubmanifold Y Z E M),
        S.inclusion = Subtype.val ∧ IsLagrangianSubmanifold w S ∧
        ∀ p : Z,
          (mfderiv IY IM S.inclusion p).range =
            (mfderiv IM IY (fun q : M => fun i => f i q) p.val).ker ∧
          (mfderiv IY IM S.inclusion p).range =
            Submodule.span ℝ (range (fun i => (X i).atPoint p.val)) := by
  intro Z
  have hx (p : M) (i : Fin n) :
      (show E from (X i).atPoint p) = actualJointHamiltonianVector w (f i) p :=
    actualJointHamiltonianVector_unique w (f i) p _ ((hX i).2 p)
  have hi (p : JointLevel (actualJointIntegralMap f) c) (i j : Fin n) :
      actualJointPoissonValue w (f i) (f j) p.val = 0 := by
    unfold actualJointPoissonValue
    rw [← hx p.val i,← hx p.val j]
    exact hcomm i j p.val
  obtain ⟨A,H,S,hincl,hL,hT⟩ := actual_original_joint_regular_level_lagrangian w f
    (fun i => (hX i).1) c hdim (fun p => hreg p.val p.property) hi
  refine ⟨A,H,S,hincl,hL,?_⟩
  intro p
  refine ⟨(hT p).1,?_⟩
  have hV : (fun i : Fin n => actualJointHamiltonianVector w (f i) p.val) =
      fun i => (X i).atPoint p.val := funext (fun i => (hx p.val i).symm)
  have h := (hT p).2
  rw [hV] at h
  exact h

#print axioms raw_original_common_level_with_given_fields
end RawOriginalJointLevel
