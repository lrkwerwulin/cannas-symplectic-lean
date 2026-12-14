import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Actual local sections for the complex-structure part of Cannas p.72,
Homework 8 #1. The topology is the operator topology on actual real
continuous endomorphisms, and the general linear group is their actual units. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section
open Set Filter Function Topology
namespace CannasHarness.Smooth.Ch12HW08ComplexTopology

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev ActualEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev ActualGL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := (ActualEnd E)ˣ
def ActualComplexStructure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {J : ActualEnd E // J*J = (-1 : ActualEnd E)}

instance : TopologicalSpace (ActualComplexStructure E) :=
  inferInstanceAs (TopologicalSpace {J : ActualEnd E // J*J=(-1:ActualEnd E)})

theorem actual_complex_structure_coe_continuous :
    Continuous (fun J : ActualComplexStructure E => J.1) := continuous_subtype_val

theorem actual_complex_structure_is_closed_poly :
    IsClosed {J : ActualEnd E | J*J=(-1:ActualEnd E)} :=
  isClosed_eq (continuous_id.mul continuous_id) continuous_const

def actualComplexConj (A : ActualGL E) (J : ActualComplexStructure E) :
    ActualComplexStructure E :=
  ⟨(A:ActualEnd E)*J.1*(↑A⁻¹:ActualEnd E), by
    calc
      _ = (A:ActualEnd E)*(J.1*((↑A⁻¹:ActualEnd E)*(A:ActualEnd E))*J.1)*(↑A⁻¹:ActualEnd E) := by
        simp only [mul_assoc]
      _ = -1 := by rw [A.inv_mul,mul_one,J.2,mul_neg_one,neg_mul,A.mul_inv]⟩

instance actualComplexUnitsAction : MulAction (ActualGL E) (ActualComplexStructure E) where
  smul := actualComplexConj
  one_smul J := by
    apply Subtype.ext
    change (1:ActualEnd E)*J.1*1=J.1
    simp
  mul_smul A B J := by
    apply Subtype.ext
    change ((A:ActualEnd E)*(B:ActualEnd E))*J.1*
      ((↑B⁻¹:ActualEnd E)*(↑A⁻¹:ActualEnd E)) =
      (A:ActualEnd E)*((B:ActualEnd E)*J.1*(↑B⁻¹:ActualEnd E))*(↑A⁻¹:ActualEnd E)
    simp only [mul_assoc]

theorem actual_complex_unit_conjugation_joint_continuous :
    Continuous (fun P : ActualGL E × ActualComplexStructure E => P.1 • P.2) := by
  have h : Continuous (fun P : ActualGL E × ActualComplexStructure E =>
      (P.1:ActualEnd E)*P.2.1*(↑P.1⁻¹:ActualEnd E)) :=
    ((Units.continuous_val.comp continuous_fst).mul
      (actual_complex_structure_coe_continuous.comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp continuous_fst)
  exact h.subtype_mk (fun P => (actualComplexConj P.1 P.2).2)

theorem actual_complex_unit_conjugation_iff_intertwines
    (A : ActualGL E) (J K : ActualComplexStructure E) :
    A • J = K ↔ (A:ActualEnd E)*J.1 = K.1*(A:ActualEnd E) := by
  constructor
  · intro h
    have e := congrArg (fun Q : ActualComplexStructure E => Q.1) h
    change (A:ActualEnd E)*J.1*(↑A⁻¹:ActualEnd E)=K.1 at e
    have h' := congrArg (fun P : ActualEnd E => P*(A:ActualEnd E)) e
    simpa only [mul_assoc,A.inv_mul,mul_one] using h'
  · intro h
    apply Subtype.ext
    change (A:ActualEnd E)*J.1*(↑A⁻¹:ActualEnd E)=K.1
    rw [h,mul_assoc,A.mul_inv,mul_one]

def actualComplexCanonicalIntertwiner (J K : ActualComplexStructure E) : ActualEnd E :=
  (1/2:ℝ) • (1-K.1*J.1)

theorem actual_complex_canonical_intertwiner_center (J : ActualComplexStructure E) :
    actualComplexCanonicalIntertwiner J J = 1 := by
  rw [actualComplexCanonicalIntertwiner,J.2,sub_neg_eq_add,← two_smul ℝ (1:ActualEnd E),smul_smul]
  norm_num

theorem actual_complex_canonical_intertwiner_exact
    (J K : ActualComplexStructure E) :
    actualComplexCanonicalIntertwiner J K * J.1 =
      K.1 * actualComplexCanonicalIntertwiner J K := by
  unfold actualComplexCanonicalIntertwiner
  rw [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one,
    mul_assoc K.1 J.1 J.1,J.2,mul_neg_one,← mul_assoc K.1 K.1 J.1,K.2,neg_one_mul]
  first | rfl | abel_nf

theorem actual_complex_canonical_intertwiner_continuous (J : ActualComplexStructure E) :
    Continuous (actualComplexCanonicalIntertwiner J) :=
  continuous_const.smul (continuous_const.sub ((actual_complex_structure_coe_continuous).mul continuous_const))

theorem actual_complex_canonical_intertwiner_distance_bound (J K : ActualComplexStructure E) :
    ‖actualComplexCanonicalIntertwiner J K-(1:ActualEnd E)‖ ≤
      (‖K.1-J.1‖*‖J.1‖)/2 := by
  have e : actualComplexCanonicalIntertwiner J K-(1:ActualEnd E) =
      (1/2:ℝ) • ((J.1-K.1)*J.1) := by
    calc
      _ = actualComplexCanonicalIntertwiner J K-actualComplexCanonicalIntertwiner J J :=
        congrArg (fun T : ActualEnd E => actualComplexCanonicalIntertwiner J K-T)
          (actual_complex_canonical_intertwiner_center J).symm
      _ = _ := by
        unfold actualComplexCanonicalIntertwiner
        rw [← smul_sub,sub_mul]
        congr 1
        first | rfl | abel_nf
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have h := norm_mul_le (J.1-K.1) J.1
  rw [norm_sub_rev] at h
  linarith


def actualComplexConjugacyWindow (J : ActualComplexStructure E) : Set (ActualComplexStructure E) :=
  {K | IsUnit (actualComplexCanonicalIntertwiner J K)}

theorem actual_complex_conjugacy_window_open [CompleteSpace E] (J : ActualComplexStructure E) :
    IsOpen (actualComplexConjugacyWindow J) :=
  Units.isOpen.preimage (actual_complex_canonical_intertwiner_continuous J)

theorem actual_complex_conjugacy_window_center (J : ActualComplexStructure E) :
    J ∈ actualComplexConjugacyWindow J := by
  change IsUnit (actualComplexCanonicalIntertwiner J J)
  rw [actual_complex_canonical_intertwiner_center]
  exact isUnit_one

theorem actual_complex_conjugacy_window_explicit_ball [CompleteSpace E]
    (J K : ActualComplexStructure E) (h : ‖K.1-J.1‖*‖J.1‖ < 2) :
    K ∈ actualComplexConjugacyWindow J := by
  let A := actualComplexCanonicalIntertwiner J K
  have hN : ‖1-A‖<1 := by
    rw [norm_sub_rev]
    exact (actual_complex_canonical_intertwiner_distance_bound J K).trans_lt (by linarith)
  change IsUnit A
  refine ⟨Units.oneSub (1-A) hN,?_⟩
  simp only [Units.val_oneSub,sub_sub_cancel]

def actualComplexLocalSection (J : ActualComplexStructure E) :
    actualComplexConjugacyWindow J → ActualGL E :=
  fun K => (show IsUnit (actualComplexCanonicalIntertwiner J K.1) from K.2).unit

theorem actual_complex_local_section_real_operator (J : ActualComplexStructure E)
    (K : actualComplexConjugacyWindow J) :
    (actualComplexLocalSection J K : ActualEnd E)=actualComplexCanonicalIntertwiner J K.1 :=
  K.2.unit_spec

theorem actual_complex_local_section_continuous [CompleteSpace E] (J : ActualComplexStructure E) :
    Continuous (actualComplexLocalSection J) := by
  apply (Units.isOpenEmbedding_val (R:=ActualEnd E)).isInducing.continuous_iff.2
  have he : (Units.val : ActualGL E → ActualEnd E) ∘ actualComplexLocalSection J =
      actualComplexCanonicalIntertwiner J ∘ Subtype.val :=
    funext (actual_complex_local_section_real_operator J)
  rw [he]
  exact (actual_complex_canonical_intertwiner_continuous J).comp continuous_subtype_val

theorem actual_complex_local_section_exact (J : ActualComplexStructure E)
    (K : actualComplexConjugacyWindow J) :
    actualComplexLocalSection J K • J=K.1 := by
  rw [actual_complex_unit_conjugation_iff_intertwines,actual_complex_local_section_real_operator]
  exact actual_complex_canonical_intertwiner_exact J K.1

theorem actual_complex_local_section_center_identity (J : ActualComplexStructure E) :
    actualComplexLocalSection J ⟨J,actual_complex_conjugacy_window_center J⟩=1 := by
  apply Units.ext
  rw [actual_complex_local_section_real_operator,actual_complex_canonical_intertwiner_center]
  rfl

#print axioms actual_complex_structure_is_closed_poly
#print axioms actual_complex_unit_conjugation_joint_continuous
#print axioms actual_complex_unit_conjugation_iff_intertwines
#print axioms actual_complex_canonical_intertwiner_exact
#print axioms actual_complex_canonical_intertwiner_distance_bound
#print axioms actual_complex_conjugacy_window_explicit_ball
#print axioms actual_complex_local_section_continuous
#print axioms actual_complex_local_section_exact
#print axioms actual_complex_local_section_center_identity
end CannasHarness.Smooth.Ch12HW08ComplexTopology
