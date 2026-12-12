import CannasHarness.Chapter21ActualHW16RankOneHermitianProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual one-outlier orbit consists precisely of the affine rank-one
orthogonal projectors. Orthogonal-basis extension furnishes a genuine unitary
representative of every line. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
open WithLp
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

omit [Fintype ι] in
def hw16OneOutlier (i₀ : ι) (a b : ℝ) (i : ι) : ℝ := if i = i₀ then a else b

def hw16OneOutlierAffineProjection (a b : ℝ) (v : V) : H :=
  ⟨(b : ℂ) • (1 : M) + ((a-b : ℝ) : ℂ) • hw16RankOneProjection v,
    selfAdjoint.mem_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
        hw16RankOneProjection_conjTranspose]
      have hb : star (b:ℂ) = (b:ℂ) := Complex.conj_ofReal b
      have hab : star ((a-b : ℝ):ℂ) = ((a-b : ℝ):ℂ) := Complex.conj_ofReal (a-b)
      rw [hb,hab])⟩

def hw16ActualUnitaryColumn (A : U) (i₀ : ι) : V := fun i => (A:M) i i₀

theorem hw16ActualUnitaryColumn_energy (A : U) (i₀ : ι) :
    hw16ProjectiveEnergy (hw16ActualUnitaryColumn A i₀) = 1 := by
  have hU : (A:M)ᴴ * (A:M) = 1 := Matrix.mem_unitaryGroup_iff'.mp A.property
  have h := congrArg (fun T : M => T i₀ i₀) hU
  change ((A:M)ᴴ * (A:M)) i₀ i₀ = (1:M) i₀ i₀ at h
  rw [Matrix.one_apply_eq,Matrix.mul_apply] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← hw16ProjectiveEnergy_dot]
  exact h

theorem hw16ActualUnitaryColumn_ne_zero (A : U) (i₀ : ι) :
    hw16ActualUnitaryColumn A i₀ ≠ 0 := by
  intro h
  have he := hw16ActualUnitaryColumn_energy A i₀
  rw [h] at he
  simp [hw16ProjectiveEnergy] at he

theorem hw16Unitary_exists_line_as_column (i₀ : ι) (v : V) (hv : v ≠ 0) :
    ∃ A : U, ∃ c : ℂ, c ≠ 0 ∧ hw16ActualUnitaryColumn A i₀ = c • v := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun he => hv (by
    have h := congrArg WithLp.ofLp he
    exact h)
  let c : ℂ := (‖u‖⁻¹ : ℝ)
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hnorm)
  let w : EuclideanSpace ℂ ι := c • u
  have hw : ‖w‖ = 1 := by
    change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ hnorm]
  have ho : Orthonormal ℂ (({i₀} : Set ι).restrict (fun _ : ι => w)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext
      ((Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp j.property).symm)
    subst j
    simp [inner_self_eq_norm_sq_to_K,hw]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  let A := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hA : A ∈ U :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨⟨A,hA⟩,c,hc,?_⟩
  funext i
  change (EuclideanSpace.basisFun ι ℂ).repr (b i₀) i = (c • v) i
  rw [hb i₀ (Set.mem_singleton i₀)]
  rfl

private theorem hw16UnitaryConjugate_singleDiagonal (A : U) (i₀ : ι) :
    (A:M) * Matrix.diagonal (fun i => if i = i₀ then (1:ℂ) else 0) * (A:M)ᴴ =
      hw16RankOneProjection (hw16ActualUnitaryColumn A i₀) := by
  ext i j
  rw [Matrix.mul_apply,hw16RankOneProjection_apply,hw16ActualUnitaryColumn_energy]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.ofReal_one,inv_one,one_mul]
  rw [Finset.sum_eq_single i₀]
  · simp [hw16ActualUnitaryColumn]
  · intro k _ h
    simp [h]
  · simp

omit [Fintype ι] in
private theorem hw16OneOutlier_diagonal_affine (i₀ : ι) (a b : ℝ) :
    (hw16RealDiagonal (hw16OneOutlier i₀ a b) : M) =
      (b : ℂ) • (1 : M) + ((a-b : ℝ) : ℂ) • Matrix.diagonal (fun i => if i = i₀ then (1:ℂ) else 0) := by
  ext i j
  change Matrix.diagonal (fun k => (hw16OneOutlier i₀ a b k : ℂ)) i j =
    (b:ℂ) * (1:M) i j + ((a-b : ℝ):ℂ) * Matrix.diagonal (fun k => if k=i₀ then (1:ℂ) else 0) i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Matrix.diagonal_apply_eq]
    by_cases h₀ : i = i₀ <;> simp [hw16OneOutlier,h₀]
  · rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h,
      mul_zero,mul_zero,add_zero]

/-- Every conjugate of the book's one-outlier diagonal is the explicit projector
associated with the outlying column of the actual unitary matrix. -/
theorem hw16OneOutlier_smul_eq_affineProjection (i₀ : ι) (a b : ℝ) (A : U) :
    A • hw16RealDiagonal (hw16OneOutlier i₀ a b) =
      hw16OneOutlierAffineProjection a b (hw16ActualUnitaryColumn A i₀) := by
  apply Subtype.ext
  change (A:M) * (hw16RealDiagonal (hw16OneOutlier i₀ a b) : M) * (A:M)ᴴ =
    (b : ℂ) • (1:M) + ((a-b : ℝ) : ℂ) • hw16RankOneProjection (hw16ActualUnitaryColumn A i₀)
  have hU : (A:M) * (A:M)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.property
  rw [hw16OneOutlier_diagonal_affine,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    mul_one,Matrix.smul_mul,Matrix.smul_mul,hU,hw16UnitaryConjugate_singleDiagonal]

theorem hw16OneOutlierAffineProjection_mem_orbit (i₀ : ι) (a b : ℝ) (v : V) (hv : v ≠ 0) :
    hw16OneOutlierAffineProjection a b v ∈
      MulAction.orbit U (hw16RealDiagonal (hw16OneOutlier i₀ a b)) := by
  obtain ⟨A,c,hc,he⟩ := hw16Unitary_exists_line_as_column i₀ v hv
  refine ⟨A,(hw16OneOutlier_smul_eq_affineProjection i₀ a b A).trans ?_⟩
  apply Subtype.ext
  change (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection (hw16ActualUnitaryColumn A i₀) =
    (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection v
  rw [he,hw16RankOneProjection_smul c hc v hv]

theorem hw16OneOutlierAffineProjection_eq_iff (a b : ℝ) (hab : a ≠ b)
    (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) :
    hw16OneOutlierAffineProjection a b v = hw16OneOutlierAffineProjection a b w ↔
      ∃ c : ℂ, v = c • w := by
  constructor
  · intro he
    apply (hw16RankOneProjection_eq_iff_line v w hv hw).mp
    have hh := congrArg Subtype.val he
    change (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection v =
      (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection w at hh
    have h₀ : ((a-b : ℝ):ℂ) • (hw16RankOneProjection v - hw16RankOneProjection w) = 0 := by
      rw [smul_sub,add_left_cancel hh,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h₀).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)))
  · intro h
    have he := (hw16RankOneProjection_eq_iff_line v w hv hw).mpr h
    apply Subtype.ext
    change (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection v =
      (b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection w
    rw [he]

#print axioms hw16ActualUnitaryColumn_energy
#print axioms hw16Unitary_exists_line_as_column
#print axioms hw16OneOutlier_smul_eq_affineProjection
#print axioms hw16OneOutlierAffineProjection_mem_orbit
#print axioms hw16OneOutlierAffineProjection_eq_iff
end CannasHarness.Smooth.Ch21HW16
