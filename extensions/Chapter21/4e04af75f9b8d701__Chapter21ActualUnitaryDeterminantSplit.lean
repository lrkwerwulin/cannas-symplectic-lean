import CannasHarness.Chapter26ActualUNativeLieGroup
import CannasHarness.Chapter21ActualUnitaryOneLieGroup

/-!
Cannas §21.2 PDF p136 b003, structural supplement to the printed U(n)
and SU(n) examples. On the actual pre-existing unitary matrix atlases
the determinant is a smooth homomorphism to the literal U(1). Any chosen
matrix index yields a smooth multiplicative section, and the translated
section through an arbitrary g certifies the actual tangent split there.
The kernel is the stock original special-unitary carrier. This does not
construct a new SU(n) atlas, or claim a new printed exercise.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitaryDeterminantSplit

open Smooth.Ch26FullUnitary Smooth.Ch26SpecialUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryOneLieGroup

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "M" => Matrix n n ℂ
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- The true complex determinant, bundled into the original 1×1 unitary
matrices. Its operation is the actual multiplication of those matrices. -/
def unitaryDet : G →* U1 where
  toFun g := ⟨matrixOf g.val.det,
    (matrix_mem_unitary_iff _).mpr (Matrix.det_of_mem_unitary g.property)⟩
  map_one' := by
    apply Subtype.ext
    change matrixOf ((1 : M).det) = (1 : Chapter21ActualUnitaryOneCircle.Mat)
    rw [Matrix.det_one]
    simpa [entry] using matrixOf_entry (1 : Chapter21ActualUnitaryOneCircle.Mat)
  map_mul' g h := by
    apply Subtype.ext
    change matrixOf ((g.val * h.val).det) = matrixOf g.val.det * matrixOf h.val.det
    rw [Matrix.det_mul, ← matrixOf_entry (matrixOf g.val.det * matrixOf h.val.det), entry_mul]
    rfl

theorem unitaryDet_entry (g : G) : entry (unitaryDet g).val = g.val.det := rfl

/-- The fibre over the identity is the literal original SU(n) condition,
not an abstract chosen kernel model. -/
theorem unitaryDet_eq_one_iff_special (g : G) :
    unitaryDet g = 1 ↔ g.val ∈ Matrix.specialUnitaryGroup n ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · intro h
    refine ⟨g.property, ?_⟩
    have h' := congrArg (fun z : U1 => entry z.val) h
    rw [unitaryDet_entry] at h'
    simpa [entry] using h'
  · rintro ⟨_, h⟩
    apply Subtype.ext
    change matrixOf g.val.det = 1
    rw [h, ← matrixOf_entry (1 : Chapter21ActualUnitaryOneCircle.Mat)]
    simp [entry]

-- Use the existing entry-corestriction criterion with its original
-- elementwise ambient norm; the U(n) source still uses its Gram atlas.
open scoped Matrix.Norms.Elementwise in
private theorem smoothToUnitaryOneByEntry
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ E H} {f : N → U1}
    (h : ContMDiff J IC ∞ (fun x => entry (f x).val)) :
    ContMDiff J IR ∞ f := by
  let L := actualAmbientEntry.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hm : ContMDiff IC 𝓘(ℝ,Chapter21ActualUnitaryOneCircle.Mat) ∞ (L : ℂ → _) :=
    L.contDiff.contMDiff
  have hh := hm.comp h
  have hval : (fun x => L (entry (f x).val)) = fun x => (f x).val :=
    funext fun x => matrixOf_entry (f x).val
  change ContMDiff J 𝓘(ℝ,Chapter21ActualUnitaryOneCircle.Mat) ∞
    (fun x => L (entry (f x).val)) at hh
  rw [hval] at hh
  intro x
  exact unitaryOne_contMDiffAt_iff_ambient.mpr hh.contMDiffAt

theorem unitaryDet_smooth : ContMDiff IK IR ∞ (unitaryDet : G → U1) := by
  apply smoothToUnitaryOneByEntry
  change ContMDiff IK IC ∞ (fun g : G => g.val.det)
  exact (actualComplexDet_contDiff_real.contMDiff).comp actualU_matrix_inclusion_smooth

/-- The diagonal matrix changing only the chosen original coordinate. -/
def detPivotMatrix (j : n) (z : ℂ) : M :=
  Matrix.diagonal (fun i => if i = j then z else 1)

theorem detPivotMatrix_det (j : n) (z : ℂ) : (detPivotMatrix j z).det = z := by
  simp [detPivotMatrix, Matrix.det_diagonal, Finset.prod_ite_eq']

omit [Fintype n] in
private theorem detPivotMatrix_one (j : n) : detPivotMatrix j 1 = 1 := by
  simp [detPivotMatrix, Matrix.diagonal_one]

private theorem detPivotMatrix_mul (j : n) (z w : ℂ) :
    detPivotMatrix j (z*w) = detPivotMatrix j z * detPivotMatrix j w := by
  simp only [detPivotMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

private theorem detPivotMatrix_mem (j : n) (z : ℂ) (hz : z ∈ unitary ℂ) :
    detPivotMatrix j z ∈ Matrix.unitaryGroup n ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change detPivotMatrix j z * (detPivotMatrix j z)ᴴ = 1
  rw [detPivotMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i = j
  · simpa [h] using hz.2
  · simp [h]

private theorem detPivotMatrix_smooth (j : n) : ContDiff ℝ ∞ (detPivotMatrix j) := by
  have he : detPivotMatrix j = fun z : ℂ => (1 : M) + (z - 1) • Matrix.single j j (1 : ℂ) := by
    funext z
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases haj : a = j
      · subst a
        simp [detPivotMatrix]
      · simp [detPivotMatrix, haj, Ne.symm haj]
    · by_cases haj : a = j
      · subst a
        simp [detPivotMatrix, hab]
      · simp [detPivotMatrix, hab, Ne.symm haj]
  rw [he]
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul_const _)

/-- A multiplicative section of the actual determinant, given a chosen
coordinate. The positive-dimension condition is explicit via j : n. -/
def detPivotSection (j : n) : U1 →* G where
  toFun z := ⟨detPivotMatrix j (entry z.val),
    detPivotMatrix_mem j _ ((matrix_mem_unitary_iff _).mp z.property)⟩
  map_one' := by
    apply Subtype.ext
    change detPivotMatrix j (entry (1 : Chapter21ActualUnitaryOneCircle.Mat)) = 1
    simpa [entry] using detPivotMatrix_one (n := n) j
  map_mul' z w := by
    apply Subtype.ext
    change detPivotMatrix j (entry (z.val * w.val)) =
      detPivotMatrix j (entry z.val) * detPivotMatrix j (entry w.val)
    rw [entry_mul, detPivotMatrix_mul]

theorem detPivotSection_smooth (j : n) : ContMDiff IR IK ∞ (detPivotSection j : U1 → G) := by
  apply actualU_smooth_of_matrix_inclusion
  change ContMDiff IR IM ∞ (fun z : U1 => detPivotMatrix j (entry z.val))
  exact (detPivotMatrix_smooth j).contMDiff.comp unitaryOneEntry_contMDiff

theorem unitaryDet_detPivotSection (j : n) (z : U1) :
    unitaryDet (detPivotSection j z) = z := by
  apply Subtype.ext
  change matrixOf ((detPivotMatrix j (entry z.val)).det) = z.val
  rw [detPivotMatrix_det, matrixOf_entry]

/-- The global section translated to go through this actual original unitary
matrix; no chosen logarithm or local phase branch is required. -/
def detSectionThrough (j : n) (g : G) (z : U1) : G :=
  detPivotSection j (z * (unitaryDet g)⁻¹) * g

theorem detSectionThrough_smooth (j : n) (g : G) :
    ContMDiff IR IK ∞ (detSectionThrough j g) := by
  have hz : ContMDiff IR IR ∞ (fun z : U1 => z * (unitaryDet g)⁻¹) :=
    unitaryOne_mul_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have h : ContMDiff IR IK ∞ (fun z : U1 => detPivotSection j (z * (unitaryDet g)⁻¹)) :=
    (detPivotSection_smooth j).comp hz
  exact actualU_native_mul_smooth.comp (h.prodMk contMDiff_const)

theorem unitaryDet_detSectionThrough (j : n) (g : G) (z : U1) :
    unitaryDet (detSectionThrough j g z) = z := by
  rw [detSectionThrough, map_mul, unitaryDet_detPivotSection]
  simp [mul_assoc]

theorem detSectionThrough_at (j : n) (g : G) :
    detSectionThrough j g (unitaryDet g) = g := by
  simp [detSectionThrough]

/-- A continuous-linear right inverse to the actual manifold derivative
on the unchanged Gram/cut charts, at every original unitary matrix. -/
theorem unitaryDet_mfderiv_split (j : n) (g : G) :
    (mfderiv IK IR (unitaryDet : G → U1) g).comp
      (mfderiv IR IK (detSectionThrough j g) (unitaryDet g)) =
    ContinuousLinearMap.id ℝ (TangentSpace IR (unitaryDet g)) := by
  let d : G → U1 := unitaryDet
  let s : U1 → G := detSectionThrough j g
  have hs : MDifferentiableAt IR IK s (d g) :=
    (detSectionThrough_smooth j g).contMDiffAt.mdifferentiableAt (by simp)
  have hd : MDifferentiableAt IK IR d (s (d g)) :=
    unitaryDet_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hh := mfderiv_comp (f := s) (g := d) (d g) hd hs
  have hcomp : d ∘ s = id := funext (unitaryDet_detSectionThrough j g)
  have hat : s (d g) = g := detSectionThrough_at j g
  rw [hcomp, mfderiv_id, hat] at hh
  exact hh.symm

theorem unitaryDet_mfderiv_surjective (j : n) (g : G) :
    Surjective (mfderiv IK IR (unitaryDet : G → U1) g) := by
  intro v
  refine ⟨mfderiv IR IK (detSectionThrough j g) (unitaryDet g) v, ?_⟩
  exact DFunLike.congr_fun (unitaryDet_mfderiv_split j g) v

#print axioms unitaryDet
#print axioms unitaryDet_eq_one_iff_special
#print axioms unitaryDet_smooth
#print axioms detPivotMatrix_det
#print axioms detPivotSection_smooth
#print axioms unitaryDet_detPivotSection
#print axioms detSectionThrough_smooth
#print axioms unitaryDet_detSectionThrough
#print axioms unitaryDet_mfderiv_split
#print axioms unitaryDet_mfderiv_surjective
end CannasHarness.Chapter21ActualUnitaryDeterminantSplit
