import CannasHarness.CodexAIGCChapter11PeriodicReeb
import CannasHarness.CodexAIGCChapter11ContactAnnihilator

/-! # The overtwisted disk criterion and Theorem 11.3(3)
Cannas da Silva, physical PDF 74:b007 item (3) and definition in b010.
This gives the typed assertion, not the periodic-orbit existence proof. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Topology
namespace CannasHarness.Smooth

abbrev Ch11DiskPlane := EuclideanSpace ℝ (Fin 2)
abbrev ch11ClosedDisk : Set Ch11DiskPlane := Metric.closedBall 0 1
abbrev ch11OpenDisk : Set Ch11DiskPlane := Metric.ball 0 1
abbrev Ch11LeafCircle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
abbrev Ch11LeafModel := EuclideanSpace ℝ (Fin 1)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Pull the actual characteristic intersection back to the disk tangent plane:
it is the inverse image of the specified tangent hyperplane under the
derivative of the disk embedding. -/
def ch11DiskCharacteristic (H : ContactStructure E M)
    (ι : Ch11DiskPlane → M) (x : Ch11DiskPlane) : Submodule ℝ Ch11DiskPlane :=
  (H.hyperplanes (ι x)).comap (mfderiv 𝓘(ℝ,Ch11DiskPlane) 𝓘(ℝ,E) ι x).toLinearMap


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Its image in the ambient tangent space is exactly the intersection of
the tangent disk plane with the actual contact hyperplane. -/
theorem ch11DiskCharacteristic_map_eq_intersection (H : ContactStructure E M)
    (ι : Ch11DiskPlane → M) (x : Ch11DiskPlane) :
    let D := (mfderiv 𝓘(ℝ,Ch11DiskPlane) 𝓘(ℝ,E) ι x).toLinearMap
    (ch11DiskCharacteristic H ι x).map D = LinearMap.range D ⊓ H.hyperplanes (ι x) := by
  let D : Ch11DiskPlane →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) (ι x) :=
    (mfderiv 𝓘(ℝ,Ch11DiskPlane) 𝓘(ℝ,E) ι x).toLinearMap
  exact Submodule.map_comap_eq D (H.hyperplanes (ι x))

/-- A characteristic singularity is a point where the entire tangent plane
of the disk lies in the contact hyperplane. -/
def ch11DiskCharacteristicSingular (H : ContactStructure E M)
    (ι : Ch11DiskPlane → M) (x : Ch11DiskPlane) : Prop :=
  ch11DiskCharacteristic H ι x = ⊤

/-- A trace of a smooth path on the regular characteristic line field.
Its endpoints are evaluated only on the unit interval. -/
def ch11IsRegularCharacteristicPath (H : ContactStructure E M)
    (ι : Ch11DiskPlane → M) (γ : ℝ → Ch11DiskPlane) : Prop :=
  ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Ch11DiskPlane) ∞ γ (Icc 0 1) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ch11OpenDisk ∧
    Module.finrank ℝ (ch11DiskCharacteristic H ι (γ t)) = 1 ∧
    mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,Ch11DiskPlane) γ (Icc 0 1) t (1 : ℝ) ∈
      ch11DiskCharacteristic H ι (γ t)

/-- Closed leaf, rather than a merely tangent curve: an embedded circle in
the regular part whose tangent is the characteristic line, saturated by
regular characteristic paths in the disk. -/
def ch11IsClosedCharacteristicLeaf (H : ContactStructure E M)
    (ι : Ch11DiskPlane → M) (C : Ch11LeafCircle → Ch11DiskPlane) : Prop :=
  IsEmbedding C ∧
  ContMDiff 𝓘(ℝ,Ch11LeafModel) 𝓘(ℝ,Ch11DiskPlane) ∞ C ∧
  range C ⊆ ch11OpenDisk ∧
  IsClosed (range C) ∧
  (∀ θ : Ch11LeafCircle,
    Module.finrank ℝ (ch11DiskCharacteristic H ι (C θ)) = 1 ∧
    LinearMap.range (mfderiv 𝓘(ℝ,Ch11LeafModel) 𝓘(ℝ,Ch11DiskPlane) C θ).toLinearMap =
      ch11DiskCharacteristic H ι (C θ)) ∧
  ∀ (γ : ℝ → Ch11DiskPlane), ch11IsRegularCharacteristicPath H ι γ →
    γ 0 ∈ range C → γ 1 ∈ range C

/-- The footnote's actual disk criterion. The bounded inside of the closed
leaf is realized by the connected component of its complement contained
in the disk interior. Exactly one point of this component is singular. -/
def ch11IsOvertwisted (H : ContactStructure E M) : Prop :=
  ∃ ι : Ch11DiskPlane → M,
    IsEmbedding (fun x : ch11ClosedDisk ↦ ι x.1) ∧
    (∃ U : Set Ch11DiskPlane, IsOpen U ∧ ch11ClosedDisk ⊆ U ∧
      ContMDiffOn 𝓘(ℝ,Ch11DiskPlane) 𝓘(ℝ,E) ∞ ι U) ∧
    (∀ x ∈ ch11ClosedDisk, Function.Injective (mfderiv 𝓘(ℝ,Ch11DiskPlane) 𝓘(ℝ,E) ι x)) ∧
    ∃ C : Ch11LeafCircle → Ch11DiskPlane, ch11IsClosedCharacteristicLeaf H ι C ∧
      ∃ p ∈ ch11OpenDisk ∩ (range C)ᶜ,
        ch11DiskCharacteristicSingular H ι p ∧
        let Ω := connectedComponentIn (range C)ᶜ p
        closure Ω ⊆ ch11OpenDisk ∧
        ∀ x ∈ Ω, ch11DiskCharacteristicSingular H ι x → x = p

/-- The complementary notion in footnote 10. -/
def ch11IsTight (H : ContactStructure E M) : Prop := ¬ ch11IsOvertwisted H

/-- Theorem 11.3(3), as printed: the overtwisted case of periodic Reeb
orbit existence for a global contact form defining the given structure.
This declaration states only the proposition and does not establish it. -/
def ch11WeinsteinOvertwistedStatement : Prop :=
  Module.finrank ℝ E = 3 →
  ∀ (H : ContactStructure E M), ch11IsOvertwisted H →
    ∀ α : Form E M 1, Ch11ContactAnnihilator.IsGlobalDefiningForm H α →
      ∀ R : SmoothVectorField E M, IsReebVectorField α R → ch11HasPeriodicIntegralCurve R

#print axioms ch11DiskCharacteristic
#print axioms ch11DiskCharacteristic_map_eq_intersection
#print axioms ch11IsClosedCharacteristicLeaf
#print axioms ch11IsOvertwisted
#print axioms ch11IsTight
#print axioms ch11WeinsteinOvertwistedStatement
end CannasHarness.Smooth
