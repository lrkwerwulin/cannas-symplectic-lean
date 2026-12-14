import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic.Linarith

/-! Original HW8 #1 symplectic carrier, with the genuine bilinear
operator norm and the actual left action by inverse pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
noncomputable section
open Set Filter Function Topology
namespace CannasHarness.Smooth.Ch12HW08SymplecticTopology

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev SympEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev SympGL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := (SympEnd E)ˣ
abbrev SympDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev SympBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] SympDual E

abbrev ActualSymplecticForms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {B : SympBilin E // (∀ x, B x x=0) ∧ Function.Injective B}

theorem actual_symplectic_form_coe_continuous :
    Continuous (fun B : ActualSymplecticForms E => B.1) := continuous_subtype_val

theorem actual_symplectic_form_skew (B : ActualSymplecticForms E) (x y : E) :
    B.1 x y = -B.1 y x := by
  have h := B.2.1 (x+y)
  simp only [map_add,add_apply] at h
  rw [B.2.1 x,B.2.1 y] at h
  linarith only [h]

theorem actual_symplectic_left_kernel_zero (B : ActualSymplecticForms E) (x : E) :
    (∀ y, B.1 x y=0) ↔ x=0 := by
  constructor
  · intro h
    apply B.2.2
    apply ContinuousLinearMap.ext
    intro y
    simpa only [map_zero,zero_apply] using h y
  · intro h y
    rw [h,map_zero,zero_apply]

theorem actual_symplectic_right_kernel_zero (B : ActualSymplecticForms E) (x : E) :
    (∀ y, B.1 y x=0) ↔ x=0 := by
  refine ⟨fun h => (actual_symplectic_left_kernel_zero B x).1 fun y => ?_,
    fun h y => by rw [h,map_zero]⟩
  rw [actual_symplectic_form_skew B x y,h y,neg_zero]

theorem actual_symplectic_unit_left (A : SympGL E) (x : E) :
    (↑A⁻¹:SympEnd E) ((A:SympEnd E) x)=x :=
  congrArg (fun T : SympEnd E => T x) A.inv_mul

theorem actual_symplectic_unit_right (A : SympGL E) (x : E) :
    (A:SympEnd E) ((↑A⁻¹:SympEnd E) x)=x :=
  congrArg (fun T : SympEnd E => T x) A.mul_inv

def actualSymplecticPullbackBilin (A : SympEnd E) (B : SympBilin E) : SympBilin E :=
  ((B.comp A).flip.comp A).flip

theorem actual_symplectic_pullback_bilin_literal (A : SympEnd E) (B : SympBilin E) (x y : E) :
    actualSymplecticPullbackBilin A B x y = B (A x) (A y) := rfl

def actualSymplecticInversePullback (A : SympGL E) (B : ActualSymplecticForms E) :
    ActualSymplecticForms E := by
  let I : SympEnd E := ↑A⁻¹
  refine ⟨actualSymplecticPullbackBilin I B.1,⟨fun x => B.2.1 (I x),?_⟩⟩
  intro x y h
  have he (z : E) : B.1 (I x) z=B.1 (I y) z := by
    have h' := congrArg (fun f : SympDual E => f ((A:SympEnd E) z)) h
    change B.1 (I x) (I ((A:SympEnd E) z))=B.1 (I y) (I ((A:SympEnd E) z)) at h'
    simpa only [I,actual_symplectic_unit_left] using h'
  have hI := B.2.2 (ContinuousLinearMap.ext he)
  have e := congrArg (A:SympEnd E) hI
  simpa only [I,actual_symplectic_unit_right] using e

instance actualSymplecticUnitsAction : MulAction (SympGL E) (ActualSymplecticForms E) where
  smul := actualSymplecticInversePullback
  one_smul B := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    rfl
  mul_smul A D B := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    rfl

theorem actual_symplectic_action_literal (A : SympGL E) (B : ActualSymplecticForms E)
    (x y : E) : (A • B).1 x y =
      B.1 ((↑A⁻¹:SympEnd E) x) ((↑A⁻¹:SympEnd E) y) := rfl

theorem actual_symplectic_action_joint_continuous :
    Continuous (fun p : SympGL E × ActualSymplecticForms E => p.1 • p.2) := by
  let X := SympGL E × ActualSymplecticForms E
  let I : X → SympEnd E := fun p => ↑p.1⁻¹
  let B : X → SympBilin E := fun p => p.2.1
  have hI : Continuous I := Units.continuous_coe_inv.comp continuous_fst
  have hB : Continuous B := actual_symplectic_form_coe_continuous.comp continuous_snd
  let flipE := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  have h₁ := flipE.continuous.comp (hB.clm_comp hI)
  have h₂ := flipE.continuous.comp (h₁.clm_comp hI)
  exact h₂.subtype_mk (fun p => (p.1 • p.2).2)

def actualSymplecticStabilizer (B : ActualSymplecticForms E) : Subgroup (SympGL E) :=
  MulAction.stabilizer (SympGL E) B

theorem actual_symplectic_stabilizer_exact (B : ActualSymplecticForms E) (A : SympGL E) :
    A ∈ actualSymplecticStabilizer B ↔
      ∀ x y : E, B.1 ((A:SympEnd E) x) ((A:SympEnd E) y)=B.1 x y := by
  change A • B = B ↔ _
  constructor
  · intro h x y
    have h' := congrArg (fun D : ActualSymplecticForms E =>
      D.1 ((A:SympEnd E) x) ((A:SympEnd E) y)) h
    rw [actual_symplectic_action_literal,actual_symplectic_unit_left,actual_symplectic_unit_left] at h'
    exact h'.symm
  · intro h
    apply Subtype.ext
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    change (A • B).1 x y=B.1 x y
    rw [actual_symplectic_action_literal]
    simpa only [actual_symplectic_unit_right] using
      (h ((↑A⁻¹:SympEnd E) x) ((↑A⁻¹:SympEnd E) y)).symm

theorem actual_symplectic_orbit_map_continuous (B : ActualSymplecticForms E) :
    Continuous (fun A : SympGL E => A • B) := by
  let I : SympGL E → SympEnd E := fun A => ↑A⁻¹
  have hI : Continuous I := Units.continuous_coe_inv
  have hB : Continuous (fun _ : SympGL E => B.1) := continuous_const
  let flipE := ContinuousLinearMap.flipₗᵢ ℝ E E ℝ
  have h₁ := flipE.continuous.comp (hB.clm_comp hI)
  have h₂ := flipE.continuous.comp (h₁.clm_comp hI)
  exact h₂.subtype_mk (fun A => (A • B).2)

#print axioms actual_symplectic_left_kernel_zero
#print axioms actual_symplectic_right_kernel_zero
#print axioms actual_symplectic_action_literal
#print axioms actual_symplectic_action_joint_continuous
#print axioms actual_symplectic_stabilizer_exact
#print axioms actual_symplectic_orbit_map_continuous

end CannasHarness.Smooth.Ch12HW08SymplecticTopology
