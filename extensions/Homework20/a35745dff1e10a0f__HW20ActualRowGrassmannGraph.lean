import CannasHarness.HW20ActualRowQuotientSplit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-! Actual graph coordinate in the original HW20(1) row quotient.
The regular pivot reads K=(BAᴴ)⁻¹BJ, while the genuine subspace
range(Bᴴ) is the graph parametrized by Aᴴ+JKᴴ. No Grassmannian
structure is transported or redefined here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraph

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => Matrix.unitaryGroup ι ℂ
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ

/-- The true nondegenerate pivot open in the original physical row level. -/
def actualRowGraphWindow (A : Z) : Set Z :=
  {B | (B.val * A.valᴴ).det ≠ 0}

theorem actualRowGraphWindow_open (A : Z) : IsOpen (actualRowGraphWindow A) :=
  isOpen_ne_fun (continuous_subtype_val.matrix_mul continuous_const).matrix_det continuous_const

theorem actualRowGraphWindow_center (A : Z) : A ∈ actualRowGraphWindow A := by
  change (A.val * A.valᴴ).det ≠ 0
  rw [A.property,Matrix.det_one]
  exact one_ne_zero

/-- An actual graph readout, as a concrete rectangular matrix. Only its
values on the original determinant window are used. -/
def actualRowGraphParameter (A B : Z) : W :=
  (B.val * A.valᴴ)⁻¹ * (B.val * actualRowComplementColumns A)

theorem actualRowGraphParameter_center (A : Z) : actualRowGraphParameter A A = 0 := by
  rw [actualRowGraphParameter,actualRowComplementColumns_annihilated,Matrix.mul_zero]

/-- The actual column graph on the verified fixed A,J splitting. -/
def actualRowGraphColumns (A : Z) (K : W) : Matrix κ ι ℂ :=
  A.valᴴ + actualRowComplementColumns A * Kᴴ

theorem actualRowGraphColumns_base (A : Z) (K : W) :
    A.val * actualRowGraphColumns A K = 1 := by
  rw [actualRowGraphColumns,Matrix.mul_add,A.property,← Matrix.mul_assoc,
    actualRowComplementColumns_annihilated,Matrix.zero_mul,add_zero]

theorem actualRowGraphColumns_normal (A : Z) (K : W) :
    (actualRowComplementColumns A)ᴴ * actualRowGraphColumns A K = Kᴴ := by
  have hA : (actualRowComplementColumns A)ᴴ * A.valᴴ = 0 := by
    rw [← Matrix.conjTranspose_mul,actualRowComplementColumns_annihilated,Matrix.conjTranspose_zero]
  rw [actualRowGraphColumns,Matrix.mul_add,hA,← Matrix.mul_assoc,
    actualRowComplementColumns_isometric,Matrix.one_mul,zero_add]

/-- Literal row reconstruction from the original native J-resolution,
with only the genuine invertible pivot hypothesis. -/
theorem actualRowGraph_rows_factor (A B : Z) (hB : B ∈ actualRowGraphWindow A) :
    B.val = (B.val * A.valᴴ) * (A.val + actualRowGraphParameter A B * (actualRowComplementColumns A)ᴴ) := by
  classical
  let J := actualRowComplementColumns A
  let T : S := B.val * A.valᴴ
  have hT : IsUnit T.det := isUnit_iff_ne_zero.mpr hB
  have hTJ : T * (T⁻¹ * (B.val * J)) = B.val * J := by
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hT,Matrix.one_mul]
  change B.val = T * (A.val + (T⁻¹ * (B.val * J)) * Jᴴ)
  calc
    B.val = B.val * (J * Jᴴ + A.valᴴ * A.val) := by
      rw [show J * Jᴴ + A.valᴴ * A.val = 1 from actualRowComplementColumns_resolution A,Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_add,← Matrix.mul_assoc B.val J Jᴴ,
      ← Matrix.mul_assoc B.val A.valᴴ A.val,Matrix.mul_add,← Matrix.mul_assoc T,hTJ,add_comm]

/-- Literal adjoint factorization used for graph ranges. -/
theorem actualRowGraph_columns_factor (A B : Z) (hB : B ∈ actualRowGraphWindow A) :
    B.valᴴ = actualRowGraphColumns A (actualRowGraphParameter A B) * (B.val * A.valᴴ)ᴴ := by
  have he := congrArg (fun X : R ↦ Xᴴ) (actualRowGraph_rows_factor A B hB)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,
    actualRowGraphColumns] using he

/-- Actual subspace range of the adjoint rectangular frame in Euclidean
ambient coordinates, not a new Grassmannian type or topology. -/
def actualRowAdjointRange (B : Z) : Submodule ℂ (EuclideanSpace ℂ κ) :=
  LinearMap.range (actualFrameEuclideanLin B.valᴴ)

private theorem frameMap_surjective_of_right_inverse (U V : S) (h : U * V = 1) :
    Surjective (actualFrameEuclideanLin U) := by
  have hh : (actualFrameEuclideanLin U).comp (actualFrameEuclideanLin V) = LinearMap.id := by
    rw [← actualFrameEuclideanLin_mul,h,actualFrameEuclideanLin_one]
  intro x
  exact ⟨actualFrameEuclideanLin V x,DFunLike.congr_fun hh x⟩

/-- The genuine subspace is exactly the graph over the center plane. -/
theorem actualRowAdjointRange_eq_graph (A B : Z) (hB : B ∈ actualRowGraphWindow A) :
    actualRowAdjointRange B = LinearMap.range
      (actualFrameEuclideanLin (actualRowGraphColumns A (actualRowGraphParameter A B))) := by
  let T : S := B.val * A.valᴴ
  have hT : IsUnit T.det := isUnit_iff_ne_zero.mpr hB
  have hI : Tᴴ * (T⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ hT,Matrix.conjTranspose_one]
  have hSurj := frameMap_surjective_of_right_inverse Tᴴ (T⁻¹)ᴴ hI
  rw [actualRowAdjointRange,actualRowGraph_columns_factor A B hB,actualFrameEuclideanLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hSurj)]

/-- The graph parameter itself is determined by its literal graph
subspace, because its first coordinate is the identity. -/
theorem actualRowGraph_range_injective (A : Z) :
    Injective (fun K : W ↦ LinearMap.range (actualFrameEuclideanLin (actualRowGraphColumns A K))) := by
  intro U V h
  apply Matrix.conjTranspose_injective
  apply actualFrameEuclideanLin_injective
  apply LinearMap.ext
  intro x
  let p := actualFrameEuclideanLin (actualRowGraphColumns A U)
  let q := actualFrameEuclideanLin (actualRowGraphColumns A V)
  let b := actualFrameEuclideanLin A.val
  let j := actualFrameEuclideanLin (actualRowComplementColumns A)ᴴ
  have hp : b.comp p = LinearMap.id := by
    change (actualFrameEuclideanLin A.val).comp
      (actualFrameEuclideanLin (actualRowGraphColumns A U)) = _
    rw [← actualFrameEuclideanLin_mul,actualRowGraphColumns_base,actualFrameEuclideanLin_one]
  have hq : b.comp q = LinearMap.id := by
    change (actualFrameEuclideanLin A.val).comp
      (actualFrameEuclideanLin (actualRowGraphColumns A V)) = _
    rw [← actualFrameEuclideanLin_mul,actualRowGraphColumns_base,actualFrameEuclideanLin_one]
  have hpq : LinearMap.range p = LinearMap.range q := h
  have hx : p x ∈ LinearMap.range q := by
    rw [← hpq]
    exact LinearMap.mem_range.mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
  have hxy : y = x := by
    have he := congrArg b hy
    change (b.comp q) y = (b.comp p) x at he
    rwa [hq,hp] at he
  subst y
  have hU : j.comp p = actualFrameEuclideanLin Uᴴ := by
    change (actualFrameEuclideanLin (actualRowComplementColumns A)ᴴ).comp
      (actualFrameEuclideanLin (actualRowGraphColumns A U)) = _
    rw [← actualFrameEuclideanLin_mul,actualRowGraphColumns_normal]
  have hV : j.comp q = actualFrameEuclideanLin Vᴴ := by
    change (actualFrameEuclideanLin (actualRowComplementColumns A)ᴴ).comp
      (actualFrameEuclideanLin (actualRowGraphColumns A V)) = _
    rw [← actualFrameEuclideanLin_mul,actualRowGraphColumns_normal]
  have he := congrArg j hy.symm
  change (j.comp p) x = (j.comp q) x at he
  rwa [hU,hV] at he

theorem actualRowGraph_eq_iff_adjointRange_eq (A B C : Z)
    (hB : B ∈ actualRowGraphWindow A) (hC : C ∈ actualRowGraphWindow A) :
    actualRowGraphParameter A B = actualRowGraphParameter A C ↔
      actualRowAdjointRange B = actualRowAdjointRange C := by
  rw [actualRowAdjointRange_eq_graph A B hB,actualRowAdjointRange_eq_graph A C hC]
  exact (actualRowGraph_range_injective A).eq_iff.symm

private theorem left_unitary_det_ne_zero (g : G) : g.val.det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := g.valᴴ)
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g.property

theorem actualRowGraphWindow_unitary (A B : Z) (g : G) :
    actualUnitaryRowMultiply g B ∈ actualRowGraphWindow A ↔ B ∈ actualRowGraphWindow A := by
  change ((g.val * B.val) * A.valᴴ).det ≠ 0 ↔ (B.val * A.valᴴ).det ≠ 0
  rw [Matrix.mul_assoc,Matrix.det_mul]
  constructor
  · intro h hz
    apply h
    rw [hz,mul_zero]
  · exact mul_ne_zero (left_unitary_det_ne_zero g)

theorem actualRowAdjointRange_unitary (g : G) (B : Z) :
    actualRowAdjointRange (actualUnitaryRowMultiply g B) = actualRowAdjointRange B := by
  have hg : g.valᴴ * g.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g.property
  change LinearMap.range (actualFrameEuclideanLin (g.val * B.val)ᴴ) = _
  rw [Matrix.conjTranspose_mul,actualFrameEuclideanLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (frameMap_surjective_of_right_inverse g.valᴴ g.val hg))]
  rfl

/-- The literal determinant domain is saturated, hence its image is an
actual open of the existing stock orbit quotient, not a new topology. -/
def actualRowGraphOrbitWindow (A : Z) : Set Q :=
  actualRowOrbitProject '' actualRowGraphWindow A

theorem actualRowGraphOrbitWindow_preimage (A : Z) :
    actualRowOrbitProject ⁻¹' actualRowGraphOrbitWindow A = actualRowGraphWindow A := by
  ext B
  constructor
  · rintro ⟨C,hC,hq⟩
    obtain ⟨g,rfl⟩ := (actualRowOrbitProject_eq_iff C B).mp hq
    exact (actualRowGraphWindow_unitary A C g).mpr hC
  · intro hB
    exact ⟨B,hB,rfl⟩

theorem actualRowGraphOrbitWindow_open (A : Z) : IsOpen (actualRowGraphOrbitWindow A) := by
  apply (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).isCoinducing.isOpen_preimage.mp
  rw [actualRowGraphOrbitWindow_preimage]
  exact actualRowGraphWindow_open A

theorem actualRowGraphParameter_same_class (A B C : Z) (hB : B ∈ actualRowGraphWindow A)
    (hC : C ∈ actualRowGraphWindow A) (hq : actualRowOrbitProject B = actualRowOrbitProject C) :
    actualRowGraphParameter A B = actualRowGraphParameter A C := by
  obtain ⟨g,rfl⟩ := (actualRowOrbitProject_eq_iff B C).mp hq
  apply (actualRowGraph_eq_iff_adjointRange_eq A B _ hB hC).mpr
  exact (actualRowAdjointRange_unitary g B).symm

/-- The actual graph parameter separates the true stock classes on the
determinant window. The relative unitary is proved directly from the
original Gram constraint and the two genuine row factorizations. -/
theorem actualRowGraphParameter_eq_iff_class (A B C : Z)
    (hB : B ∈ actualRowGraphWindow A) (hC : C ∈ actualRowGraphWindow A) :
    actualRowGraphParameter A B = actualRowGraphParameter A C ↔
      actualRowOrbitProject B = actualRowOrbitProject C := by
  refine ⟨?_,actualRowGraphParameter_same_class A B C hB hC⟩
  intro hK
  let T : S := B.val * A.valᴴ
  let U : S := C.val * A.valᴴ
  let g : S := U * T⁻¹
  let X : R := A.val + actualRowGraphParameter A C * (actualRowComplementColumns A)ᴴ
  have hT : IsUnit T.det := isUnit_iff_ne_zero.mpr hB
  have hfB : B.val = T * X := by
    dsimp [T,X]
    rw [← hK]
    exact actualRowGraph_rows_factor A B hB
  have hfC : C.val = U * X := actualRowGraph_rows_factor A C hC
  have hMul : g * B.val = C.val := by
    rw [hfB,hfC]
    change (U * T⁻¹) * (T * X) = U * X
    rw [Matrix.mul_assoc U T⁻¹,← Matrix.mul_assoc T⁻¹ T,Matrix.nonsing_inv_mul _ hT,Matrix.one_mul]
  have hg : g * gᴴ = 1 := by
    calc
      _ = g * (B.val * B.valᴴ) * gᴴ := by rw [B.property,Matrix.mul_one]
      _ = (g * B.val) * (g * B.val)ᴴ := by
        rw [Matrix.conjTranspose_mul g B.val]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMul,C.property]
  let u : G := ⟨g,Matrix.mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hg)⟩
  exact (actualRowOrbitProject_eq_iff B C).mpr ⟨u,Subtype.ext hMul⟩

/-- This graph readout of an actual quotient class is independent of its
representative, on the true determinant window. -/
def actualRowGraphOrbitParameter (A : Z) (q : ↥(actualRowGraphOrbitWindow A)) : W :=
  actualRowGraphParameter A (Classical.choose q.property)

theorem actualRowGraphOrbitParameter_class (A B : Z) (hB : B ∈ actualRowGraphWindow A) :
    actualRowGraphOrbitParameter A ⟨actualRowOrbitProject B,⟨B,hB,rfl⟩⟩ =
      actualRowGraphParameter A B := by
  let q : ↥(actualRowGraphOrbitWindow A) := ⟨actualRowOrbitProject B,⟨B,hB,rfl⟩⟩
  let C := Classical.choose q.property
  have hC := Classical.choose_spec q.property
  exact actualRowGraphParameter_same_class A C B hC.1 hB hC.2

#print axioms actualRowGraphWindow_open
#print axioms actualRowGraphWindow_center
#print axioms actualRowGraph_rows_factor
#print axioms actualRowGraph_columns_factor
#print axioms actualRowAdjointRange_eq_graph
#print axioms actualRowGraph_range_injective
#print axioms actualRowGraph_eq_iff_adjointRange_eq
#print axioms actualRowGraphOrbitWindow_open
#print axioms actualRowGraphParameter_same_class
#print axioms actualRowGraphParameter_eq_iff_class
#print axioms actualRowGraphOrbitParameter_class
end CannasHarness.Smooth.HW20ActualRowGrassmannGraph
