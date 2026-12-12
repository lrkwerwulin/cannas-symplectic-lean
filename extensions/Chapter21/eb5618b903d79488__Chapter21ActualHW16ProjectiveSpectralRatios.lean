import CannasHarness.Chapter21ActualHW16ProjectiveAffineAtlas

/-! The inverse of the spectral projection correspondence reads the usual
affine complex ratios directly from entries of the ambient Hermitian matrix.
The eigenspaces at the two printed eigenvalues are also identified literally. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open WithLp
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

theorem hw16OneOutlierAffineProjection_mulVec (a b : ℝ) (v x : V) :
    (hw16OneOutlierAffineProjection a b v : M) *ᵥ x =
      (b : ℂ) • x + ((a-b : ℝ) : ℂ) • (hw16RankOneProjection v *ᵥ x) := by
  change ((b:ℂ) • (1:M) + ((a-b : ℝ):ℂ) • hw16RankOneProjection v) *ᵥ x = _
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]

/-- The simple eigenvalue's eigenspace is precisely the whole complex line. -/
theorem homework16_4_outlier_eigenspace_is_line (a b : ℝ) (hab : a ≠ b)
    (v x : V) (hv : v ≠ 0) :
    x ∈ hw16ActualEigenspace (hw16OneOutlierAffineProjection a b v : M) (a:ℂ) ↔
      ∃ c : ℂ, x = c • v := by
  rw [hw16ActualEigenspace_mem_iff,hw16OneOutlierAffineProjection_mulVec]
  have ha : (a:ℂ) • x = (b:ℂ) • x + ((a-b:ℝ):ℂ) • x := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have hd : ((a-b:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)
  rw [ha]
  constructor
  · intro h
    have he := add_left_cancel h
    have h₀ : ((a-b:ℝ):ℂ) • (hw16RankOneProjection v *ᵥ x - x) = 0 := by
      rw [smul_sub,he,sub_self]
    have hx : hw16RankOneProjection v *ᵥ x = x :=
      sub_eq_zero.mp ((smul_eq_zero.mp h₀).resolve_left hd)
    exact ⟨_,hx.symm.trans (hw16RankOneProjection_mulVec v x)⟩
  · rintro ⟨c,rfl⟩
    rw [Matrix.mulVec_smul,hw16RankOneProjection_mulVec_self _ hv]

/-- The repeated eigenvalue's eigenspace is exactly the Hermitian orthogonal
hyperplane to the chosen line. -/
theorem homework16_4_repeated_eigenspace_is_hyperplane (a b : ℝ) (hab : a ≠ b)
    (v x : V) (hv : v ≠ 0) :
    x ∈ hw16ActualEigenspace (hw16OneOutlierAffineProjection a b v : M) (b:ℂ) ↔
      inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 x) = 0 := by
  rw [hw16ActualEigenspace_mem_iff,hw16OneOutlierAffineProjection_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm]
  change (b:ℂ) • x + ((a-b:ℝ):ℂ) • (hw16RankOneProjection v *ᵥ x) = (b:ℂ) • x ↔
    (star v ⬝ᵥ x) = 0
  have hd : ((a-b:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)
  constructor
  · intro h
    have he : ((a-b:ℝ):ℂ) • (hw16RankOneProjection v *ᵥ x) = 0 :=
      add_left_cancel (h.trans (add_zero ((b:ℂ) • x)).symm)
    exact (hw16RankOneProjection_kernel v x hv).mp ((smul_eq_zero.mp he).resolve_left hd)
  · intro h
    rw [(hw16RankOneProjection_kernel v x hv).mpr h,smul_zero,add_zero]

/-- The denominator of the inverse projective affine chart on the ambient
Hermitian space. The entire real offset b is removed. -/
def hw16ProjectiveSpectralDenominator (i : ι) (b : ℝ) (η : H) : ℂ :=
  (η:M) i i - (b:ℂ)

def hw16ProjectiveSpectralRead (i₀ i : ι) (b : ℝ) (η : H) : hw16ProjectiveModel i₀ :=
  fun j => (η:M) (Equiv.swap i₀ i j.val) i / hw16ProjectiveSpectralDenominator i b η

omit [DecidableEq ι] in
private theorem hw16Hermitian_entry_smooth (i j : ι) :
    ContDiff ℝ ∞ (fun T : H => (T:M) i j) :=
  ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.comp
    (selfAdjoint.submodule ℝ M).subtypeL).contDiff

theorem hw16ProjectiveSpectralRead_smoothOn (i₀ i : ι) (b : ℝ) :
    ContDiffOn ℝ ∞ (hw16ProjectiveSpectralRead i₀ i b)
      {η | hw16ProjectiveSpectralDenominator i b η ≠ 0} := by
  apply contDiffOn_pi.mpr
  intro j
  have hg : ContDiff ℝ ∞ (hw16ProjectiveSpectralDenominator i b) :=
    (hw16Hermitian_entry_smooth i i).sub contDiff_const
  exact (hw16Hermitian_entry_smooth (Equiv.swap i₀ i j.val) i).contDiffOn.mul
    (hg.contDiffOn.inv (fun _ h => h))

theorem hw16ProjectiveSpectralDenominator_affine (i : ι) (a b : ℝ) (v : V) :
    hw16ProjectiveSpectralDenominator i b (hw16OneOutlierAffineProjection a b v) =
      ((a-b:ℝ):ℂ) * ((hw16ProjectiveEnergy v : ℂ)⁻¹ * (v i * star (v i))) := by
  change (b:ℂ) * (1:M) i i + ((a-b:ℝ):ℂ) * hw16RankOneProjection v i i - (b:ℂ) = _
  rw [Matrix.one_apply_eq,mul_one,hw16RankOneProjection_apply]
  ring

theorem hw16ProjectiveSpectralDenominator_affine_ne_zero (i : ι) (a b : ℝ) (hab : a ≠ b)
    (v : V) (hv : v ≠ 0) (hi : v i ≠ 0) :
    hw16ProjectiveSpectralDenominator i b (hw16OneOutlierAffineProjection a b v) ≠ 0 := by
  rw [hw16ProjectiveSpectralDenominator_affine]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab))
    (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hw16ProjectiveEnergy_pos hv).ne'))
      (mul_ne_zero hi (star_ne_zero.mpr hi)))

/-- Exact affine ratios, computed from the same literal orbit in the ambient
native matrix coordinates. -/
theorem hw16ProjectiveSpectralRead_affine (i₀ i : ι) (a b : ℝ) (hab : a ≠ b)
    (v : V) (hv : v ≠ 0) (hi : v i ≠ 0) :
    hw16ProjectiveSpectralRead i₀ i b (hw16OneOutlierAffineProjection a b v) =
      hw16ProjectiveAffineRead i₀ i v := by
  funext j
  let k := Equiv.swap i₀ i j.val
  have hk : k ≠ i := fun h => j.property
    ((Equiv.swap i₀ i).injective (h.trans (Equiv.swap_apply_left i₀ i).symm))
  have hnum : (hw16OneOutlierAffineProjection a b v : M) k i =
      ((a-b:ℝ):ℂ) * ((hw16ProjectiveEnergy v : ℂ)⁻¹ * (v k * star (v i))) := by
    change (b:ℂ) * (1:M) k i + ((a-b:ℝ):ℂ) * hw16RankOneProjection v k i = _
    rw [Matrix.one_apply_ne hk,mul_zero,zero_add,hw16RankOneProjection_apply]
  change (hw16OneOutlierAffineProjection a b v : M) k i /
    hw16ProjectiveSpectralDenominator i b (hw16OneOutlierAffineProjection a b v) = v k / v i
  have hd : ((a-b:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)
  have he : (hw16ProjectiveEnergy v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hw16ProjectiveEnergy_pos hv).ne'
  have hs : star (v i) ≠ 0 := star_ne_zero.mpr hi
  rw [hnum,hw16ProjectiveSpectralDenominator_affine]
  field_simp

#print axioms homework16_4_outlier_eigenspace_is_line
#print axioms homework16_4_repeated_eigenspace_is_hyperplane
#print axioms hw16ProjectiveSpectralRead_smoothOn
#print axioms hw16ProjectiveSpectralDenominator_affine_ne_zero
#print axioms hw16ProjectiveSpectralRead_affine
end CannasHarness.Smooth.Ch21HW16
