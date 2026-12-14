import CannasHarness.Chapter30ActualMovingKernelSmoothChart

/-!
# Transition coefficients for two actual moving-kernel windows

The coefficient from the fixed fibre at a to the fixed fibre at b is
the restriction of S_b(x) inverse times S_a(x), for the *same* transports
that define the two kernel charts.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped Ring ContDiff

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal continuous map v ↦ v − Qv with codomain the kernel of the projection Q. -/
def kernelCodomainProjection (Q : E →L[ℝ] E) (hq : Q * Q = Q) : E →L[ℝ] Q.ker :=
  (1 - Q).codRestrict Q.ker fun v => by
    have hv := congrArg (fun F : E →L[ℝ] E => F v) hq
    change Q (Q v) = Q v at hv
    change Q (v - Q v) = 0
    rw [map_sub, hv, sub_self]

theorem kernelCodomainProjection_eq_of_mem (Q : E →L[ℝ] E) (hq : Q * Q = Q)
    (v : E) (hv : Q v = 0) : (kernelCodomainProjection Q hq v : E) = v := by
  change v - Q v = v
  rw [hv, sub_zero]

variable (P : X → E →L[ℝ] E) (U : Set X) (a b c : X)

/-- The actual common open base domain of the two already constructed charts. -/
def kernelOverlap : Set X :=
  kernelWindow P U a ∩ kernelWindow P U b

/-- A totalized coefficient, obtained by continuous inclusion, the two old
transports and the fixed kernel projection. On the actual overlap, the image
of the ambient product already lies in that kernel. -/
noncomputable def kernelChange (hb : P b * P b = P b) (x : X) :
    (P a).ker →L[ℝ] (P b).ker :=
  (kernelCodomainProjection (P b) hb).comp
    (((kernelTransport P b x)⁻¹ʳ * kernelTransport P a x).comp (P a).ker.subtypeL)

/-- The codomain projection does not alter the ambient operator product, on the
actual overlap and on an actual vector in the fixed source kernel. -/
theorem kernelChange_value (ha : P a * P a = P a) (hb : P b * P b = P b)
    (hIdem : ∀ z ∈ U, P z * P z = P z) {x : X}
    (hx : x ∈ kernelOverlap P U a b) (v : (P a).ker) :
    (kernelChange P a b hb x v : E) =
      ((kernelTransport P b x)⁻¹ʳ * kernelTransport P a x) v := by
  change (kernelCodomainProjection (P b) hb
    ((kernelTransport P b x)⁻¹ʳ (kernelTransport P a x v)) : E) = _
  have hi := hIdem x hx.1.1
  have hp : P x (kernelTransport P a x v) = 0 :=
    projectionTransport_maps_kernel (P x) (P a) hi ha v v.2
  have hq : P b ((kernelTransport P b x)⁻¹ʳ (kernelTransport P a x v)) = 0 :=
    projectionTransport_inverse_maps_kernel (P x) (P b) hi hb hx.2.2 _ hp
  exact kernelCodomainProjection_eq_of_mem (P b) hb _ hq

theorem kernelChange_refl (ha : P a * P a = P a)
    (hIdem : ∀ z ∈ U, P z * P z = P z) {x : X}
    (hx : x ∈ kernelWindow P U a) :
    kernelChange P a a ha x = ContinuousLinearMap.id ℝ (P a).ker := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [kernelChange_value P U a a ha ha hIdem ⟨hx, hx⟩ v]
  exact operator_inverse_apply_apply (kernelTransport P a x) hx.2 v

/-- The coefficient cocycle on the exact triple overlap. Every factor is the
same particular operator used in the corresponding kernel chart. -/
theorem kernelChange_cocycle (ha : P a * P a = P a) (hb : P b * P b = P b)
    (hc : P c * P c = P c) (hIdem : ∀ z ∈ U, P z * P z = P z) {x : X}
    (hxa : x ∈ kernelWindow P U a) (hxb : x ∈ kernelWindow P U b)
    (hxc : x ∈ kernelWindow P U c) :
    (kernelChange P b c hc x).comp (kernelChange P a b hb x) =
      kernelChange P a c hc x := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  have eab := kernelChange_value P U a b ha hb hIdem ⟨hxa,hxb⟩ v
  have ebc := kernelChange_value P U b c hb hc hIdem ⟨hxb,hxc⟩
    (kernelChange P a b hb x v)
  have eac := kernelChange_value P U a c ha hc hIdem ⟨hxa,hxc⟩ v
  change ((kernelChange P b c hc x (kernelChange P a b hb x v)) : E) =
    (kernelChange P a c hc x v : E)
  rw [ebc, eab, eac]
  change (kernelTransport P c x)⁻¹ʳ
    (kernelTransport P b x ((kernelTransport P b x)⁻¹ʳ (kernelTransport P a x v))) =
    (kernelTransport P c x)⁻¹ʳ (kernelTransport P a x v)
  rw [operator_apply_inverse_apply (kernelTransport P b x) hxb.2]

theorem kernelChange_reverse (ha : P a * P a = P a) (hb : P b * P b = P b)
    (hIdem : ∀ z ∈ U, P z * P z = P z) {x : X}
    (hx : x ∈ kernelOverlap P U a b) :
    (kernelChange P b a ha x).comp (kernelChange P a b hb x) =
      ContinuousLinearMap.id ℝ (P a).ker :=
  (kernelChange_cocycle P U a b a ha hb ha hIdem hx.1 hx.2 hx.1).trans
    (kernelChange_refl P U a ha hIdem hx.1)

/-- Its base-preserving lift to the fixed product coordinate spaces. -/
noncomputable def kernelProductChange (hb : P b * P b = P b)
    (w : X × (P a).ker) : X × (P b).ker :=
  (w.1, kernelChange P a b hb w.1 w.2)

section Smooth

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace E]

theorem kernelOverlap_isOpen {n : ℕ∞ω} (hU : IsOpen U) (hP : ContDiffOn ℝ n P U) :
    IsOpen (kernelOverlap P U a b) :=
  (kernelWindow_isOpen P U a hU (kernelTransport_contDiffOn P U a hP).continuousOn).inter
    (kernelWindow_isOpen P U b hU (kernelTransport_contDiffOn P U b hP).continuousOn)

theorem kernelChange_contDiffOn {n : ℕ∞ω} (hP : ContDiffOn ℝ n P U)
    (hb : P b * P b = P b) :
    ContDiffOn ℝ n (kernelChange P a b hb) (kernelOverlap P U a b) := by
  have ha' := (kernelTransport_contDiffOn P U a hP).mono
    (fun z (hz : z ∈ kernelOverlap P U a b) => hz.1.1)
  have hb' := (kernelTransport_inverse_contDiffOn P U b hP).mono
    (fun z (hz : z ∈ kernelOverlap P U a b) => hz.2)
  unfold kernelChange
  exact contDiffOn_const.clm_comp ((hb'.mul ha').clm_comp contDiffOn_const)

/-- Joint smoothness into the actual fixed-kernel Banach subspace model, and
not just into the ambient E. -/
theorem kernelProductChange_contDiffOn {n : ℕ∞ω} (hP : ContDiffOn ℝ n P U)
    (hb : P b * P b = P b) :
    ContDiffOn ℝ n (kernelProductChange P a b hb)
      (Prod.fst ⁻¹' kernelOverlap P U a b) := by
  have hK := (kernelChange_contDiffOn P U a b hP hb).comp
    (contDiff_fst.contDiffOn (s :=
      (Prod.fst : X × (P a).ker → X) ⁻¹' kernelOverlap P U a b)) (fun _ hw => hw)
  exact contDiff_fst.contDiffOn.prodMk (hK.clm_apply contDiff_snd.contDiffOn)

end Smooth

end Cannas.ActualMovingKernel
