import CannasHarness.Chapter25ActualHW19RectangularMoment
import Mathlib.Topology.Instances.Matrix

/-! The actual corrected zero level of the book's rectangular action, not
an abstract orbit relation. The projection invariant is squared column Gram. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 520000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch26HW20
open Ch25HW19Unitary Ch25HW19Rectangular
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

local notation "Aₘ" => Matrix ι κ ℂ
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "KD" => (K →L[ℝ] ℝ)
local instance : NormedAddCommGroup K :=
  (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))
local instance : NormedAddCommGroup KD := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ KD := ContinuousLinearMap.toNormedSpace

abbrev RowStiefel (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] :=
  {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}

theorem correctedRectCovector_zero_iff (A : Aₘ) :
    traceDual (correctedRectGram A) = (0 : KD) ↔ A * Aᴴ = (1 : M) := by
  have h : traceDual (correctedRectGram A) = (0 : KD) ↔ correctedRectGram A = 0 := by
    constructor
    · intro h
      apply (traceDualEquiv (ι := ι)).injective
      change traceDual (correctedRectGram A) = traceDual 0
      simpa only [map_zero] using h
    · intro h
      rw [h,map_zero]
  exact h.trans (correctedRectGram_zero_level A)

/-- Although the preceding printed sign fails as a moment convention, its
zero level as a set is literally unchanged by this overall negation. -/
theorem printedRectGram_eq_neg_corrected (A : Aₘ) :
    printedRectGram A = -correctedRectGram A := by
  apply Subtype.ext
  change (printedRectGram A : M) = -(correctedRectGram A : M)
  rw [printedRectGram_exact,correctedRectGram_exact,complex_inv_twoI]
  simp only [sub_eq_add_neg,neg_smul,neg_neg,smul_add,smul_neg,neg_add_rev,add_comm]

theorem printedRectCovector_zero_iff (A : Aₘ) :
    traceDual (printedRectGram A) = (0 : KD) ↔ A * Aᴴ = (1 : M) := by
  rw [printedRectGram_eq_neg_corrected,map_neg,neg_eq_zero]
  exact correctedRectCovector_zero_iff A

def momentZeroEquivRows :
    {A : Aₘ // traceDual (correctedRectGram A) = (0 : KD)} ≃ₜ RowStiefel ι κ :=
  Homeomorph.setCongr (Set.ext correctedRectCovector_zero_iff)

theorem momentZeroEquivRows_coe (a : {A : Aₘ // traceDual (correctedRectGram A) = (0 : KD)}) :
    ((momentZeroEquivRows a : RowStiefel ι κ) : Aₘ) = a := rfl

theorem rowLeft_mem (g : U) (a : RowStiefel ι κ) :
    ((g : M) * (a : Aₘ)) * ((g : M) * (a : Aₘ))ᴴ = (1 : M) := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (a : Aₘ),a.2,Matrix.one_mul]
  exact (Unitary.mem_iff.mp g.property).2

/-- The orbit relation uses actual matrix multiplication on the true level. -/
instance rowUnitaryAction : MulAction U (RowStiefel ι κ) where
  smul g a := ⟨(g : M) * (a : Aₘ),rowLeft_mem g a⟩
  one_smul a := Subtype.ext (Matrix.one_mul (a : Aₘ))
  mul_smul g h a := Subtype.ext (Matrix.mul_assoc (g : M) (h : M) (a : Aₘ))

theorem rowUnitary_smul_coe (g : U) (a : RowStiefel ι κ) :
    ((g • a : RowStiefel ι κ) : Aₘ) = (g : M) * (a : Aₘ) := rfl

theorem rowUnitary_smul_is_ambient (g : U) (a : RowStiefel ι κ) :
    ((g • a : RowStiefel ι κ) : Aₘ) =
      (actualRectangularUnitaryAction (ι := ι) (κ := κ)).action g (a : Aₘ) := rfl

theorem continuous_rowUnitaryAction :
    Continuous (fun p : U × RowStiefel ι κ => p.1 • p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)

theorem rowUnitary_free {g h : U} {a : RowStiefel ι κ} (he : g • a = h • a) : g = h := by
  apply Subtype.ext
  have q := congrArg (fun v : RowStiefel ι κ => (v : Aₘ) * (a : Aₘ)ᴴ) he
  simp only [rowUnitary_smul_coe,Matrix.mul_assoc,a.2,Matrix.mul_one] at q
  exact q

def rowProjector (a : RowStiefel ι κ) : Matrix κ κ ℂ := (a : Aₘ)ᴴ * (a : Aₘ)

theorem rowProjector_hermitian (a : RowStiefel ι κ) :
    (rowProjector a)ᴴ = rowProjector a := by
  simp [rowProjector,Matrix.conjTranspose_mul]

theorem rowProjector_idempotent (a : RowStiefel ι κ) :
    rowProjector a * rowProjector a = rowProjector a := by
  unfold rowProjector
  rw [Matrix.mul_assoc (a : Aₘ)ᴴ,← Matrix.mul_assoc (a : Aₘ),a.2,Matrix.one_mul]

theorem row_coe_mul_projector (a : RowStiefel ι κ) :
    (a : Aₘ) * rowProjector a = (a : Aₘ) := by
  rw [rowProjector,← Matrix.mul_assoc,a.2,Matrix.one_mul]

theorem projector_mul_row_star (a : RowStiefel ι κ) :
    rowProjector a * (a : Aₘ)ᴴ = (a : Aₘ)ᴴ := by
  rw [rowProjector,Matrix.mul_assoc,a.2,Matrix.mul_one]

theorem rowProjector_smul (g : U) (a : RowStiefel ι κ) :
    rowProjector (g • a) = rowProjector a := by
  simp only [rowProjector,rowUnitary_smul_coe,Matrix.conjTranspose_mul]
  have hg : (g : M)ᴴ * (g : M) = 1 := (Unitary.mem_iff.mp g.property).1
  rw [Matrix.mul_assoc (a : Aₘ)ᴴ,← Matrix.mul_assoc (g : M)ᴴ,hg,Matrix.one_mul]

theorem rowProjector_eq_iff_exists_smul {a b : RowStiefel ι κ} :
    rowProjector a = rowProjector b ↔ ∃ g : U, g • a = b := by
  constructor
  · intro h
    let G : M := (b : Aₘ) * (a : Aₘ)ᴴ
    have hGs : Gᴴ = (a : Aₘ) * (b : Aₘ)ᴴ := by simp [G,Matrix.conjTranspose_mul]
    have hL : Gᴴ * G = 1 := by
      rw [hGs,show G=(b : Aₘ)*(a : Aₘ)ᴴ from rfl,Matrix.mul_assoc (a : Aₘ),
        ← Matrix.mul_assoc (b : Aₘ)ᴴ]
      change (a : Aₘ) * (rowProjector b * (a : Aₘ)ᴴ) = 1
      rw [←h,projector_mul_row_star,a.2]
    have hR : G * Gᴴ = 1 := by
      rw [hGs,show G=(b : Aₘ)*(a : Aₘ)ᴴ from rfl,Matrix.mul_assoc (b : Aₘ),
        ← Matrix.mul_assoc (a : Aₘ)ᴴ]
      change (b : Aₘ) * (rowProjector a * (b : Aₘ)ᴴ) = 1
      rw [h,projector_mul_row_star,b.2]
    let g : U := ⟨G,Unitary.mem_iff.mpr ⟨hL,hR⟩⟩
    refine ⟨g,Subtype.ext ?_⟩
    change ((b : Aₘ) * (a : Aₘ)ᴴ) * (a : Aₘ) = (b : Aₘ)
    rw [Matrix.mul_assoc]
    change (b : Aₘ) * rowProjector a = (b : Aₘ)
    rw [h,row_coe_mul_projector]
  · rintro ⟨g,rfl⟩
    exact (rowProjector_smul g a).symm

theorem rowProjector_exact_orbits (a b : RowStiefel ι κ) :
    MulAction.orbitRel U (RowStiefel ι κ) a b ↔ rowProjector a = rowProjector b := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact (rowProjector_eq_iff_exists_smul (a:=b) (b:=a)).symm.trans eq_comm

theorem continuous_rowProjector :
    Continuous (rowProjector : RowStiefel ι κ → Matrix κ κ ℂ) :=
  continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_subtype_val

#print axioms correctedRectCovector_zero_iff
#print axioms printedRectCovector_zero_iff
#print axioms momentZeroEquivRows
#print axioms rowUnitary_smul_is_ambient
#print axioms continuous_rowUnitaryAction
#print axioms rowUnitary_free
#print axioms rowProjector_hermitian
#print axioms rowProjector_idempotent
#print axioms rowProjector_exact_orbits
#print axioms continuous_rowProjector
end CannasHarness.Smooth.Ch26HW20
