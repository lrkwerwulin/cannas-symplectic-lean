import CannasHarness.HW20ActualRowQuotientChart
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-! The topology of the existing actual HW20(1) row orbit quotient.
The projector descends on the precise present left unitary action.
The projection is open by the present row homeomorphisms. The only
compactness statements are explicitly conditional on compactness of
the literal row level; no historical object is restored below. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowOrbitTopology

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowOrbitWindow
open CannasHarness.Smooth.HW20ActualRowQuotientChart

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => Matrix.unitaryGroup ι ℂ
local notation "P" => Matrix κ κ ℂ
local notation "S" => Matrix ι ι ℂ
local instance orbitMulAction : MulAction G Z := actualRowOrbitMulAction ι κ

private theorem actualRowProjector_invariant (g : G) (A : Z) :
    (actualUnitaryRowMultiply g A).valᴴ * (actualUnitaryRowMultiply g A).val = A.valᴴ * A.val := by
  have hg : g.valᴴ * g.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g.property
  rw [actualUnitaryRowMultiply_val,Matrix.conjTranspose_mul]
  calc
    _ = A.valᴴ * ((g.valᴴ * g.val) * A.val) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg,Matrix.one_mul]

/-- Use the present action and its named quotient projection. The
relative matrix is the actual C·Bᴴ and is shown unitary from equality
of projectors and the true rectangular Gram relations. -/
private theorem actualRowProjector_reflects_class (B C : Z) (h : B.valᴴ * B.val = C.valᴴ * C.val) :
    actualRowOrbitProject B = actualRowOrbitProject C := by
  let M : S := C.val * B.valᴴ
  have hu : M * Mᴴ = 1 := by
    change (C.val * B.valᴴ) * (C.val * B.valᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc C.val B.valᴴ,← Matrix.mul_assoc B.valᴴ B.val C.valᴴ,h,
      Matrix.mul_assoc C.valᴴ C.val C.valᴴ,C.property,Matrix.mul_one,C.property]
  let g : G := ⟨M,Matrix.mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hu)⟩
  apply (actualRowOrbitProject_eq_iff B C).mpr
  refine ⟨g,Subtype.ext ?_⟩
  change (C.val * B.valᴴ) * B.val = C.val
  rw [Matrix.mul_assoc C.val B.valᴴ B.val,h,← Matrix.mul_assoc C.val C.valᴴ C.val,
    C.property,Matrix.one_mul]

/-- The ordinary orthogonal projector on each genuine orbit of the
original rectangular row level, with no topological change. -/
def actualRowOrbitProjector : Q → P :=
  Quotient.lift (fun A : Z ↦ A.valᴴ * A.val) (by
    intro B C h
    obtain ⟨g,hg⟩ := (actualRowOrbitProject_eq_iff B C).mp (Quotient.sound h)
    rw [← hg,actualRowProjector_invariant])

theorem actualRowOrbitProjector_apply (A : Z) :
    actualRowOrbitProjector (actualRowOrbitProject A) = A.valᴴ * A.val := rfl

theorem actualRowOrbitProjector_continuous : Continuous (actualRowOrbitProjector : Q → P) := by
  apply (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).continuous_iff.mpr
  change Continuous (fun A : Z ↦ A.valᴴ * A.val)
  exact continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_subtype_val

theorem actualRowOrbitProjector_injective : Function.Injective (actualRowOrbitProjector : Q → P) := by
  intro q r h
  obtain ⟨B,rfl⟩ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q
  obtain ⟨C,rfl⟩ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective r
  exact actualRowProjector_reflects_class B C h

/-- Unconditional. A new topology on its image is not being used to
define the original orbit quotient. -/
theorem actualRowOrbit_t2Space : T2Space Q :=
  T2Space.of_injective_continuous actualRowOrbitProjector_injective actualRowOrbitProjector_continuous

/-- Saturation is the literal union of the currently verified
translations of the actual set by all elements of the current group. -/
theorem actualRowOrbitProject_saturation_eq (U : Set Z) :
    actualRowOrbitProject ⁻¹' (actualRowOrbitProject '' U) =
      ⋃ g : G, (actualRowTranslate g) '' U := by
  ext C
  constructor
  · rintro ⟨B,hB,hq⟩
    obtain ⟨g,hg⟩ := (actualRowOrbitProject_eq_iff B C).mp hq
    exact mem_iUnion.mpr ⟨g,⟨B,hB,hg⟩⟩
  · intro hC
    obtain ⟨g,B,hB,hg⟩ := mem_iUnion.mp hC
    exact ⟨B,hB,(actualRowOrbitProject_eq_iff B C).mpr ⟨g,hg⟩⟩

theorem actualRowOrbitProject_isOpenMap : IsOpenMap (actualRowOrbitProject : Z → Q) := by
  intro U hU
  apply (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).isCoinducing.isOpen_preimage.mp
  rw [actualRowOrbitProject_saturation_eq]
  exact isOpen_iUnion fun g : G ↦ (actualRowTranslate g).isOpenMap U hU

/-- Unconditional, independently of any compactness argument. -/
theorem actualRowOrbit_secondCountable : SecondCountableTopology Q :=
  (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).secondCountableTopology
    actualRowOrbitProject_isOpenMap

/-- Exact compactness transfer: the input row-compactness proof is
deliberately not re-created, imported or instantiated in this packet. -/
theorem actualRowOrbit_compactSpace_of_rows (hRows : CompactSpace Z) : CompactSpace Q := by
  letI := hRows
  let h := actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)
  exact h.surjective.compactSpace h.continuous

theorem actualRowOrbitProjector_closedEmbedding_of_rows (hRows : CompactSpace Z) :
    IsClosedEmbedding (actualRowOrbitProjector : Q → P) := by
  letI := actualRowOrbit_compactSpace_of_rows hRows
  exact actualRowOrbitProjector_continuous.isClosedEmbedding actualRowOrbitProjector_injective

#print axioms actualRowOrbitProjector_apply
#print axioms actualRowOrbitProjector_continuous
#print axioms actualRowOrbitProjector_injective
#print axioms actualRowOrbit_t2Space
#print axioms actualRowOrbitProject_saturation_eq
#print axioms actualRowOrbitProject_isOpenMap
#print axioms actualRowOrbit_secondCountable
#print axioms actualRowOrbit_compactSpace_of_rows
#print axioms actualRowOrbitProjector_closedEmbedding_of_rows
end CannasHarness.Smooth.HW20ActualRowOrbitTopology
