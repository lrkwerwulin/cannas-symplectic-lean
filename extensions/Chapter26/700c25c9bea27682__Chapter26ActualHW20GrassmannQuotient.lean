import CannasHarness.Chapter26ActualHW20ComplexPlanes
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.ContinuousMap.Basic

/-! Reduction of the actual rectangular zero level by its actual unitary
action. We identify the orbit quotient with all complex k-planes, with
their intrinsic orthogonal-projection topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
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

theorem rowStiefel_entry_norm_le_one (a : RowStiefel ι κ) (i : ι) (j : κ) :
    ‖(a : Aₘ) i j‖ ≤ 1 := by
  have h0 := congrArg (fun B : M => (B i i).re) a.property
  have hs : (∑ l : κ, Complex.normSq ((a : Aₘ) i l)) = 1 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re] using h0
  have hle : Complex.normSq ((a : Aₘ) i j) ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun l _ => Complex.normSq_nonneg ((a : Aₘ) i l)) (Finset.mem_univ j)
  rw [Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg ((a : Aₘ) i j)]

theorem rowStiefel_isCompact :
    IsCompact {A : Aₘ | A * Aᴴ = (1 : M)} := by
  have hcl : IsClosed {A : Aₘ | A * Aᴴ = (1 : M)} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hcl ?_
  intro A hA
  apply Set.mem_matrix.mpr
  intro i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact rowStiefel_entry_norm_le_one (⟨A,hA⟩ : RowStiefel ι κ) i j

instance rowsCompactSpace : CompactSpace (RowStiefel ι κ) :=
  isCompact_iff_compactSpace.mp rowStiefel_isCompact

abbrev ActualMomentZero (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] :=
  {A : Matrix ι κ ℂ // traceDual (correctedRectGram A) = 0}

instance momentZeroUnitaryAction : MulAction U (ActualMomentZero ι κ) where
  smul g a := momentZeroEquivRows.symm (g • momentZeroEquivRows a)
  one_smul a := by
    change momentZeroEquivRows.symm ((1 : U) • momentZeroEquivRows a) = a
    rw [one_smul,Homeomorph.symm_apply_apply]
  mul_smul g h a := by
    change momentZeroEquivRows.symm ((g*h) • momentZeroEquivRows a) =
      momentZeroEquivRows.symm (g • momentZeroEquivRows (momentZeroEquivRows.symm (h • momentZeroEquivRows a)))
    rw [Homeomorph.apply_symm_apply,mul_smul]

theorem momentZeroEquivRows_smul (g : U) (a : ActualMomentZero ι κ) :
    momentZeroEquivRows (g • a) = g • momentZeroEquivRows a :=
  momentZeroEquivRows.apply_symm_apply _

theorem momentZero_smul_eq_actual (g : U) (a : ActualMomentZero ι κ) :
    ((g • a : ActualMomentZero ι κ) : Aₘ) =
      (actualRectangularUnitaryAction (ι := ι) (κ := κ)).action g a := rfl

instance momentZeroCompactSpace : CompactSpace (ActualMomentZero ι κ) :=
  momentZeroEquivRows.symm.surjective.compactSpace momentZeroEquivRows.symm.continuous

variable [DecidableEq κ]

/-- Standard Grassmannian topology of convergence of orthogonal projectors.
It is constructed intrinsically on the spaces, not transported from this orbit quotient. -/
instance complexPlanesTopology {k : ℕ} : TopologicalSpace (ActualComplexPlanes κ k) :=
  TopologicalSpace.induced complexPlaneProjector inferInstance

instance complexPlanesHausdorff {k : ℕ} : T2Space (ActualComplexPlanes κ k) :=
  (show IsEmbedding (complexPlaneProjector : ActualComplexPlanes κ k → Matrix κ κ ℂ) from
    ⟨⟨rfl⟩,complexPlaneProjector_injective⟩).t2Space

theorem continuous_framePlane :
    Continuous (framePlane : RowStiefel ι κ → ActualComplexPlanes κ (Fintype.card ι)) :=
  continuous_induced_rng.mpr (by
    have h : complexPlaneProjector ∘ (framePlane : RowStiefel ι κ → _) = rowProjector :=
      funext complexPlaneProjector_of_frame
    rw [h]
    exact continuous_rowProjector)

def momentZeroPlane (a : ActualMomentZero ι κ) : ActualComplexPlanes κ (Fintype.card ι) :=
  framePlane (momentZeroEquivRows a)

theorem momentZeroPlane_isQuotientMap :
    IsQuotientMap (momentZeroPlane : ActualMomentZero ι κ → ActualComplexPlanes κ (Fintype.card ι)) :=
  IsQuotientMap.of_surjective_continuous
    (framePlane_surjective.comp momentZeroEquivRows.surjective)
    (continuous_framePlane.comp momentZeroEquivRows.continuous)

theorem momentZeroPlane_exact_orbits (a b : ActualMomentZero ι κ) :
    MulAction.orbitRel U (ActualMomentZero ι κ) a b ↔ momentZeroPlane a = momentZeroPlane b := by
  change MulAction.orbitRel U (ActualMomentZero ι κ) a b ↔
    framePlane (momentZeroEquivRows a) = framePlane (momentZeroEquivRows b)
  rw [← framePlane_exact_orbits, MulAction.orbitRel_apply, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,(momentZeroEquivRows_smul g b).symm.trans (congrArg momentZeroEquivRows hg)⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,momentZeroEquivRows.injective ((momentZeroEquivRows_smul g b).trans hg)⟩

/-- Homework 20 (1): the actual corrected moment zero level, quotiented by
the original U(k) action, is the Grassmannian of all complex k-planes. -/
def homework20_1_complex_grassmannian :
    MulAction.orbitRel.Quotient U (ActualMomentZero ι κ) ≃ₜ
      ActualComplexPlanes κ (Fintype.card ι) := by
  let f : C(ActualMomentZero ι κ, ActualComplexPlanes κ (Fintype.card ι)) :=
    ⟨momentZeroPlane,momentZeroPlane_isQuotientMap.continuous⟩
  have hf : IsQuotientMap f := momentZeroPlane_isQuotientMap
  exact (Homeomorph.Quotient.congrRight (r' := Setoid.ker f)
    momentZeroPlane_exact_orbits).trans (IsQuotientMap.homeomorph (f := f) hf)

theorem homework20_1_grassmannian_mk (a : ActualMomentZero ι κ) :
    homework20_1_complex_grassmannian (Quotient.mk (MulAction.orbitRel U (ActualMomentZero ι κ)) a) = momentZeroPlane a := rfl

theorem homework20_1_grassmannian_range (a : ActualMomentZero ι κ) :
    (homework20_1_complex_grassmannian (Quotient.mk (MulAction.orbitRel U (ActualMomentZero ι κ)) a)).1 =
      LinearMap.range ((a : Aₘ)ᴴ.toEuclideanLin) := rfl

#print axioms rowStiefel_entry_norm_le_one
#print axioms rowStiefel_isCompact
#print axioms momentZero_smul_eq_actual
#print axioms momentZeroPlane_isQuotientMap
#print axioms momentZeroPlane_exact_orbits
#print axioms homework20_1_complex_grassmannian
#print axioms homework20_1_grassmannian_range
end CannasHarness.Smooth.Ch26HW20
