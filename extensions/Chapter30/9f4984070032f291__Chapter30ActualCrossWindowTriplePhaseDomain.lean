import CannasHarness.Chapter30ActualCrossWindowLiteralPhaseLift

/-! The actual comparison domain for three phase windows:
the first lift must land in the second lift's source, and the
original representative must be in the direct lift's source.
All maps live on this exact open subtype; no totalized inverse
or extension of a germ is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3250000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30ActualNativeOrbitWindow

variable {G D E K₁ K₂ K₃ L₁ L₂ L₃ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]
  [NormedAddCommGroup K₃] [NormedSpace ℝ K₃] [TopologicalSpace L₃] [ChartedSpace K₃ L₃]
local notation "ID" => 𝓘(ℝ,D)
local notation "IK₁" => 𝓘(ℝ,K₁)
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "IK₃" => 𝓘(ℝ,K₃)
variable {ψ : SmoothAction D G E M} {a₁ : L₁→M} {a₂ : L₂→M} {a₃ : L₃→M}
  {g₁₂ g₂₃ g₁₃ : G} {u : L₁} {v : L₂} {w : L₃}
  (A : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₂) ψ a₁ a₂ g₁₂ u v)
  (B : ActualCrossWindowPhaseLift (K₁:=K₂) (K₂:=K₃) ψ a₂ a₃ g₂₃ v w)
  (C : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₃) ψ a₁ a₃ g₁₃ u w)

def actualCrossWindowTripleDomain : Opens A.domain :=
  ⟨A.lift⁻¹'(B.domain:Set L₂) ∩ (Subtype.val : A.domain→L₁)⁻¹'(C.domain:Set L₁),
    (B.domain.isOpen.preimage A.lift_smooth.continuous).inter
      (C.domain.isOpen.preimage continuous_subtype_val)⟩

theorem actual_cross_window_triple_domain_spec (x : A.domain) :
    x∈actualCrossWindowTripleDomain A B C ↔ A.lift x∈B.domain ∧ x.val∈C.domain :=
  Iff.rfl

def actualCrossWindowTripleCenter : actualCrossWindowTripleDomain A B C :=
  let p : A.domain := ⟨u,A.center_mem⟩
  have h : A.lift p∈B.domain := by
    change A.lift ⟨u,A.center_mem⟩∈B.domain
    rw [A.lift_center]
    exact B.center_mem
  ⟨p,⟨h,C.center_mem⟩⟩

def actualCrossWindowTripleMiddle (x : actualCrossWindowTripleDomain A B C) : B.domain :=
  ⟨A.lift x.val,x.property.1⟩

def actualCrossWindowTripleDirect (x : actualCrossWindowTripleDomain A B C) : C.domain :=
  ⟨x.val.val,x.property.2⟩

theorem actual_cross_window_triple_middle_center :
    actualCrossWindowTripleMiddle A B C (actualCrossWindowTripleCenter A B C)=⟨v,B.center_mem⟩ :=
  Subtype.ext A.lift_center

theorem actual_cross_window_triple_direct_center :
    actualCrossWindowTripleDirect A B C (actualCrossWindowTripleCenter A B C)=⟨u,C.center_mem⟩ :=
  rfl

def actualCrossWindowTriplePhase (x : actualCrossWindowTripleDomain A B C) : G :=
  B.phase (actualCrossWindowTripleMiddle A B C x)*A.phase x.val

def actualCrossWindowTripleLift : actualCrossWindowTripleDomain A B C→L₃ :=
  B.lift∘actualCrossWindowTripleMiddle A B C

theorem actual_cross_window_triple_phase_center :
    actualCrossWindowTriplePhase A B C (actualCrossWindowTripleCenter A B C)=1 := by
  change B.phase (actualCrossWindowTripleMiddle A B C (actualCrossWindowTripleCenter A B C))*
    A.phase ⟨u,A.center_mem⟩=1
  rw [actual_cross_window_triple_middle_center,A.phase_center,B.phase_center,one_mul]

theorem actual_cross_window_triple_lift_center :
    actualCrossWindowTripleLift A B C (actualCrossWindowTripleCenter A B C)=w := by
  unfold actualCrossWindowTripleLift
  change B.lift (actualCrossWindowTripleMiddle A B C (actualCrossWindowTripleCenter A B C))=w
  rw [actual_cross_window_triple_middle_center,B.lift_center]

theorem actual_cross_window_triple_middle_smooth :
    ContMDiff IK₁ IK₂ ∞ (actualCrossWindowTripleMiddle A B C) := by
  apply (ContMDiff.subtypeVal_comp_iff B.domain _).mp
  exact A.lift_smooth.comp contMDiff_subtype_val

theorem actual_cross_window_triple_direct_smooth :
    ContMDiff IK₁ IK₁ ∞ (actualCrossWindowTripleDirect A B C) := by
  apply (ContMDiff.subtypeVal_comp_iff C.domain _).mp
  exact (contMDiff_subtype_val (U:=A.domain)).comp contMDiff_subtype_val

theorem actual_cross_window_triple_phase_smooth
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun x : G×G=>x.1*x.2)) :
    ContMDiff IK₁ ID ∞ (actualCrossWindowTriplePhase A B C) :=
  hmul.comp ((B.phase_smooth.comp (actual_cross_window_triple_middle_smooth A B C)).prodMk
    (A.phase_smooth.comp contMDiff_subtype_val))

theorem actual_cross_window_triple_lift_smooth :
    ContMDiff IK₁ IK₃ ∞ (actualCrossWindowTripleLift A B C) :=
  B.lift_smooth.comp (actual_cross_window_triple_middle_smooth A B C)

private theorem actual_triple_native_open_val_local_diffeomorph
    {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace L] [ChartedSpace V L] (U : Opens L) :
    IsLocalDiffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (Subtype.val : U→L) := by
  intro x
  let Q := actualNativeOpenInclusionPartial (E:=V) U x
  have hx : x∈Q.source := by
    rw [actual_native_open_inclusion_partial_source (E:=V)]
    exact mem_univ _
  exact ⟨Q,hx,fun _ _=>rfl⟩

theorem actual_cross_window_triple_lift_localDiffeomorph
    (hA : IsLocalDiffeomorph IK₁ IK₂ ∞ A.lift)
    (hB : IsLocalDiffeomorph IK₂ IK₃ ∞ B.lift) :
    IsLocalDiffeomorph IK₁ IK₃ ∞ (actualCrossWindowTripleLift A B C) := by
  let U := actualCrossWindowTripleDomain A B C
  let f := actualCrossWindowTripleMiddle A B C
  have hI := actual_triple_native_open_val_local_diffeomorph (V:=K₁) U
  have hJ : IsLocalDiffeomorph IK₁ IK₂ ∞ ((Subtype.val : B.domain→L₂)∘f) :=
    fun x=>(hI x).comp IK₂ L₂ (hA x.val)
  have hf := actual_native_local_diff_lift_open_target IK₁ B.domain f hJ
  exact fun x=>(hf x).comp IK₃ L₃ (hB (f x))

#print axioms actual_cross_window_triple_domain_spec
#print axioms actual_cross_window_triple_phase_center
#print axioms actual_cross_window_triple_phase_smooth
#print axioms actual_cross_window_triple_lift_localDiffeomorph
end CannasHarness.Smooth.Ch30ActualCrossWindow
