import CannasHarness.Chapter11HoferNativeCompactSmallBoundaryCoefficients

/-! Even real and odd imaginary extension in the actual left Cayley
source coordinate. The source conjugation is across s=0, not t=0.
The derivative gluing criterion distinguishes the true normal and
tangential compatibility components. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Function Set
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

def nativeHoferCRClosedLeft : Set P := {z|z.1≤0}
def nativeHoferCRClosedRight : Set P := {z|0≤z.1}
def nativeHoferCROpenLeft : Set P := {z|z.1<0}

def nativeHoferSourceMirror : P→L[ℝ]P :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem native_hofer_source_mirror_apply (z : P) :
    nativeHoferSourceMirror z=(-z.1,z.2) := rfl

theorem native_hofer_source_mirror_fixed {z : P} (hz : z.1=0) :
    nativeHoferSourceMirror z=z := by
  apply Prod.ext
  · change -z.1=z.1
    rw [hz,neg_zero]
  · rfl

theorem native_hofer_source_mirror_involutive : Involutive nativeHoferSourceMirror := by
  intro z
  rw [native_hofer_source_mirror_apply,native_hofer_source_mirror_apply]
  exact Prod.ext (neg_neg _) rfl

theorem native_hofer_source_mirror_normal : nativeHoferSourceMirror domainS=-domainS := by
  apply Prod.ext
  · rfl
  · change (0:ℝ)= -0
    exact neg_zero.symm

theorem native_hofer_source_mirror_tangent : nativeHoferSourceMirror domainT=domainT := by
  apply Prod.ext
  · change -(0:ℝ)=0
    exact neg_zero
  · rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def nativeHoferTargetConjugation : (V×V)→L[ℝ](V×V) :=
  (ContinuousLinearMap.fst ℝ V V).prod (-(ContinuousLinearMap.snd ℝ V V))

theorem native_hofer_target_conjugation_apply (v : V×V) :
    nativeHoferTargetConjugation v=(v.1,-v.2) := rfl

theorem native_hofer_target_conjugation_fixed {v : V×V} (hv : v.2=0) :
    nativeHoferTargetConjugation v=v := by
  apply Prod.ext
  · rfl
  · change -v.2=v.2
    rw [hv,neg_zero]

theorem native_hofer_target_conjugation_involutive :
    Involutive (nativeHoferTargetConjugation : (V×V)→L[ℝ](V×V)) := by
  intro v
  rw [native_hofer_target_conjugation_apply,native_hofer_target_conjugation_apply]
  exact Prod.ext rfl (neg_neg _)

theorem native_hofer_target_conjugation_anticommutes (v : V×V) :
    nativeHoferTargetConjugation (nativeHoferBoundaryStandardJ v)=
      -(nativeHoferBoundaryStandardJ (nativeHoferTargetConjugation v)) := by
  rw [native_hofer_target_conjugation_apply,native_hofer_boundary_standard_J_apply,
    native_hofer_target_conjugation_apply,native_hofer_boundary_standard_J_apply]
  exact Prod.ext (congrArg Neg.neg (neg_neg _).symm) rfl

def nativeHoferEvenOddExtension (v : P→V×V) (z : P) : V×V :=
  if z.1≤0 then v z else nativeHoferTargetConjugation (v (nativeHoferSourceMirror z))

theorem native_hofer_even_odd_left (v : P→V×V) {z : P} (hz : z∈nativeHoferCRClosedLeft) :
    nativeHoferEvenOddExtension v z=v z := if_pos hz

theorem native_hofer_even_odd_right (v : P→V×V) {U : Set P}
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0) {z : P} (hU : z∈U)
    (hz : z∈nativeHoferCRClosedRight) :
    nativeHoferEvenOddExtension v z=nativeHoferTargetConjugation (v (nativeHoferSourceMirror z)) := by
  by_cases h : z.1≤0
  · have he : z.1=0 := le_antisymm h hz
    rw [native_hofer_even_odd_left v h,native_hofer_source_mirror_fixed he]
    exact (native_hofer_target_conjugation_fixed (hTrace z hU he)).symm
  · exact if_neg h

theorem native_hofer_even_odd_exact_parity (v : P→V×V) {U : Set P}
    (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0) {z : P} (hz : z∈U) :
    nativeHoferEvenOddExtension v (nativeHoferSourceMirror z)=
      nativeHoferTargetConjugation (nativeHoferEvenOddExtension v z) := by
  by_cases h : z.1≤0
  · rw [native_hofer_even_odd_left v h,
      native_hofer_even_odd_right v hTrace (hMirror hz) (by
        change 0≤ -z.1
        exact neg_nonneg.mpr h),native_hofer_source_mirror_involutive z]
  · have h' : 0≤z.1 := (lt_of_not_ge h).le
    rw [native_hofer_even_odd_right v hTrace hz h',native_hofer_even_odd_left v (by
      change -z.1≤0
      exact neg_nonpos.mpr h'),native_hofer_target_conjugation_involutive _]

def nativeHoferMirroredDerivative (D : P→L[ℝ](V×V)) : P→L[ℝ](V×V) :=
  (nativeHoferTargetConjugation : (V×V)→L[ℝ](V×V)).comp (D.comp nativeHoferSourceMirror)

theorem native_hofer_mirrored_derivative_normal (D : P→L[ℝ](V×V)) :
    nativeHoferMirroredDerivative D domainS= -(nativeHoferTargetConjugation (D domainS)) := by
  change nativeHoferTargetConjugation (D (nativeHoferSourceMirror domainS))=_
  rw [native_hofer_source_mirror_normal,map_neg,map_neg]

theorem native_hofer_mirrored_derivative_tangent (D : P→L[ℝ](V×V)) :
    nativeHoferMirroredDerivative D domainT=nativeHoferTargetConjugation (D domainT) := by
  change nativeHoferTargetConjugation (D (nativeHoferSourceMirror domainT))=_
  rw [native_hofer_source_mirror_tangent]

theorem native_hofer_mirrored_derivative_preserves_standard_CR (D : P→L[ℝ](V×V))
    (h : D domainT=nativeHoferBoundaryStandardJ (D domainS)) :
    nativeHoferMirroredDerivative D domainT=
      nativeHoferBoundaryStandardJ (nativeHoferMirroredDerivative D domainS) := by
  rw [native_hofer_mirrored_derivative_tangent,native_hofer_mirrored_derivative_normal,h,
    native_hofer_target_conjugation_anticommutes,map_neg]

private theorem tangent_basis_ext {D₁ D₂ : P→L[ℝ](V×V)}
    (hS : D₁ domainS=D₂ domainS) (hT : D₁ domainT=D₂ domainT) : D₁=D₂ := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : z.1 • domainS+z.2 • domainT=z := by
    apply Prod.ext <;> simp [domainS,domainT]
  calc
    _=D₁ (z.1 • domainS+z.2 • domainT) := congrArg D₁ hz.symm
    _=D₂ (z.1 • domainS+z.2 • domainT) := by simp only [map_add,map_smul,hS,hT]
    _=_ := congrArg D₂ hz

private theorem zero_of_own_negative {x : V} (hx : -x=x) : x=0 := by
  have h : (2:ℝ) • x=0 := by
    calc
      _=x+x := two_smul ℝ x
      _=(-x)+x := congrArg (fun y : V=>y+x) hx.symm
      _=0 := neg_add_cancel x
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Exact first-order compatibility: even components must have
zero normal derivative, odd components zero tangent derivative. -/
theorem native_hofer_mirrored_derivative_eq_iff (D : P→L[ℝ](V×V)) :
    nativeHoferMirroredDerivative D=D ↔ (D domainS).1=0 ∧ (D domainT).2=0 := by
  constructor
  · intro h
    have hS := congrArg (fun L : P→L[ℝ](V×V)=>L domainS) h
    have hT := congrArg (fun L : P→L[ℝ](V×V)=>L domainT) h
    rw [native_hofer_mirrored_derivative_normal,native_hofer_target_conjugation_apply] at hS
    rw [native_hofer_mirrored_derivative_tangent,native_hofer_target_conjugation_apply] at hT
    exact ⟨zero_of_own_negative (congrArg Prod.fst hS),zero_of_own_negative (congrArg Prod.snd hT)⟩
  · rintro ⟨hS,hT⟩
    apply tangent_basis_ext
    · rw [native_hofer_mirrored_derivative_normal,native_hofer_target_conjugation_apply]
      apply Prod.ext
      · change -(D domainS).1=(D domainS).1
        rw [hS,neg_zero]
      · exact neg_neg _
    · rw [native_hofer_mirrored_derivative_tangent,native_hofer_target_conjugation_apply]
      exact Prod.ext rfl (by rw [hT,neg_zero])

theorem native_hofer_standard_CR_gives_mirror_compatibility (D : P→L[ℝ](V×V))
    (hCR : D domainT=nativeHoferBoundaryStandardJ (D domainS)) (hReal : (D domainT).2=0) :
    nativeHoferMirroredDerivative D=D := by
  apply (native_hofer_mirrored_derivative_eq_iff D).mpr
  exact ⟨(congrArg Prod.snd hCR).symm.trans hReal,hReal⟩

#print axioms native_hofer_even_odd_exact_parity
#print axioms native_hofer_mirrored_derivative_preserves_standard_CR
#print axioms native_hofer_mirrored_derivative_eq_iff
#print axioms native_hofer_standard_CR_gives_mirror_compatibility
end CannasHarness.Smooth.Ch11HoferNativeBoundary
