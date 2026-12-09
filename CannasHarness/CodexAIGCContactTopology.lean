import CannasHarness.CodexAIGCContact
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The contact volume criterion and periodic Reeb orbits

Cannas da Silva, §§10.2 and 11.3. The block skew matrix gives
the Pfaffian criterion for the nonvanishing of α ∧ (dα)ⁿ.
For the historical Weinstein cases we encode the overtwisted disk
of the book's footnote by its boundary leaf and one singularity.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

abbrev ContactModel (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ContactModel n) M]
  [IsManifold 𝓘(ℝ, ContactModel n) ∞ M]

/-- Nonvanishing of α ∧ (dα)ⁿ at the given point, in determinant form. -/
def contactVolumeNonzero (α : Form (ContactModel n) M 1) (p : M) : Prop :=
  let e := fun i : Fin (2 * n + 1) ↦ EuclideanSpace.single i (1 : ℝ)
  let a : Matrix (Option (Fin (2 * n + 1))) (Option (Fin (2 * n + 1))) ℝ :=
    fun
      | none, none => 0
      | none, some j => Form.eval₁ α p (e j)
      | some i, none => -Form.eval₁ α p (e i)
      | some i, some j => Form.eval₂ (Form.exteriorDerivative α) p (e i) (e j)
  a.det ≠ 0

/-- Proposition 10.3. A smooth hyperplane field is locally cut out by
nowhere-zero one-forms. The determinant tests precisely the displayed
wedge product of each of those forms. -/
def contactVolumeCriterionStatement (H : HyperplaneField (ContactModel n) M) : Prop :=
  (∀ p : M, Module.finrank ℝ ((TangentSpace 𝓘(ℝ, ContactModel n) p) ⧸ H p) = 1) →
  (∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ α : Form (ContactModel n) M 1, IsDefiningFormOn H α U) →
  ((∃ C : ContactStructure (ContactModel n) M, C.hyperplanes = H) ↔
    ∀ (U : Set M) (α : Form (ContactModel n) M 1), IsOpen U →
      IsDefiningFormOn H α U → ∀ p ∈ U, contactVolumeNonzero α p)

section Weinstein

abbrev DiskPlane := EuclideanSpace ℝ (Fin 2)
abbrev Disk := Metric.closedBall (0 : DiskPlane) 1

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ContactModel 1) X]
  [IsManifold 𝓘(ℝ, ContactModel 1) ∞ X]

/-- The counterclockwise tangent vector to the unit circle in the source disk. -/
def diskBoundaryTangent (z : DiskPlane) : DiskPlane :=
  WithLp.toLp 2 ![-z 1, z 0]

/-- Overtwistedness in the book's footnote, using the disk cut out by
the closed leaf. Nonsingularity on the boundary makes the boundary
a closed characteristic leaf, rather than a singular set. -/
def IsOvertwistedByDisk (α : Form (ContactModel 1) X 1) : Prop :=
  ∃ f : DiskPlane → X,
    ContMDiffOn 𝓘(ℝ, DiskPlane) 𝓘(ℝ, ContactModel 1) ∞ f Disk ∧
    Topology.IsEmbedding (fun z : ↥Disk ↦ f z.val) ∧
    (∀ z ∈ Disk, Function.Injective
      (mfderivWithin 𝓘(ℝ, DiskPlane) 𝓘(ℝ, ContactModel 1) f Disk z)) ∧
    (∀ z ∈ Metric.sphere (0 : DiskPlane) 1,
      let df := mfderivWithin 𝓘(ℝ, DiskPlane) 𝓘(ℝ, ContactModel 1) f Disk z
      Form.eval₁ α (f z) (df (diskBoundaryTangent z)) = 0 ∧
        ∃ v : DiskPlane, Form.eval₁ α (f z) (df v) ≠ 0) ∧
    ∃! z : DiskPlane, z ∈ Metric.ball 0 1 ∧
      ∀ v : DiskPlane,
        Form.eval₁ α (f z)
          (mfderivWithin 𝓘(ℝ, DiskPlane) 𝓘(ℝ, ContactModel 1) f Disk z v) = 0

/-- Theorem 11.3, in the stated three historical cases for closed contact 3-manifolds. -/
def weinsteinHistoricalCasesStatement [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (α : Form (ContactModel 1) X 1) (R : SmoothVectorField (ContactModel 1) X) : Prop :=
  Form.IsContactForm α → IsReebVectorField α R →
  (Nonempty (X ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∨
    (∃ p : X, Nontrivial (HomotopyGroup.Pi 2 X p)) ∨ IsOvertwistedByDisk α) →
    ∃ (γ : ℝ → X) (T : ℝ), 0 < T ∧ IsMIntegralCurve (I := 𝓘(ℝ, ContactModel 1)) γ R.atPoint ∧
      ∀ t : ℝ, γ (t + T) = γ t

end Weinstein
end CannasHarness.Smooth
