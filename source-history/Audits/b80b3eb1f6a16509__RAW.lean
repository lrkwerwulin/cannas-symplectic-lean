import CannasHarness.Chapter30ActualMovingKernelHomeomorphOverlap

namespace Cannas.ActualMovingKernel.OverlapRaw

open Set
open scoped Ring

section Literal

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (P : X → E →L[ℝ] E) (U : Set X) (a b c x : X)
  (hU : IsOpen U) (hP : ContDiffOn ℝ ⊤ P U)
  (h : ∀ z ∈ U, P z * P z = P z)
  (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
  (hxa : x ∈ kernelWindow P U a) (hxb : x ∈ kernelWindow P U b)
  (hxc : x ∈ kernelWindow P U c)

example : IsOpen (kernelWindow P U a ∩ kernelWindow P U b) :=
  kernelOverlap_isOpen P U a b hU hP

example (v : (P a).ker) :
    ((kernelChange P a b (h b hb) x v) : E) =
       ((P x * P b + (1 - P x) * (1 - P b))⁻¹ʳ *
         (P x * P a + (1 - P x) * (1 - P a))) v :=
  kernelChange_value P U a b (h a ha) (h b hb) h ⟨hxa,hxb⟩ v

example :
    ContDiffOn ℝ ⊤ (fun w : X × (P a).ker => (w.1, kernelChange P a b (h b hb) w.1 w.2))
      (Prod.fst ⁻¹' (kernelWindow P U a ∩ kernelWindow P U b)) :=
  kernelProductChange_contDiffOn P U a b hP (h b hb)

example :
    ContDiffOn ℝ ⊤ (fun w : X × (P b).ker => (w.1, kernelChange P b a (h a ha) w.1 w.2))
      (Prod.fst ⁻¹' (kernelWindow P U a ∩ kernelWindow P U b)) :=
  (kernelProductChange_contDiffOn P U b a hP (h a ha)).mono (fun _ w => ⟨w.2,w.1⟩)

example (v : (P a).ker) :
    kernelChange P b a (h a ha) x (kernelChange P a b (h b hb) x v) = v :=
  DFunLike.congr_fun (kernelChange_reverse P U a b (h a ha) (h b hb) h ⟨hxa,hxb⟩) v

example (v : (P c).ker) :
    kernelChange P b a (h a ha) x (kernelChange P c b (h b hb) x v) =
      kernelChange P c a (h a ha) x v :=
  DFunLike.congr_fun
    (kernelChange_cocycle P U c b a (h c hc) (h b hb) (h a ha) h hxc hxb hxa) v

example (v : (P a).ker) :
    (kernelChart P U b hP hb h).symm
      (kernelOverlapReframe P U a b hP h ha (⟨x,⟨hxa,hxb⟩⟩,v)) =
      (⟨x,hxb⟩, kernelChange P a b (h b hb) x v) :=
  kernelOverlap_chart_inverse_formula P U a b hP h ha hb (⟨x,⟨hxa,hxb⟩⟩,v)

example (v : (P a).ker) :
    (kernelOverlapHomeomorph P U b c hP h hb hc
      (⟨x,⟨hxb,hxc⟩⟩,
        (kernelOverlapHomeomorph P U a b hP h ha hb (⟨x,⟨hxa,hxb⟩⟩,v)).2)).2 =
    (kernelOverlapHomeomorph P U a c hP h ha hc (⟨x,⟨hxa,hxc⟩⟩,v)).2 :=
  kernelOverlapHomeomorph_fibre_cocycle P U a b c hP h ha hb hc hxa hxb hxc v

end Literal

section TwoDifferentKernels

private abbrev V := ℝ × ℝ

private noncomputable def P (x : ℝ) : V →L[ℝ] V :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem P_apply (x : ℝ) (v : V) :
    P x v = (v.1 + x * v.2, 0) := by
  simp [P, smul_eq_mul]

private theorem P_idem (x : ℝ) : P x * P x = P x := by
  apply ContinuousLinearMap.ext
  intro v
  change P x (P x v) = P x v
  simp [P_apply]

private theorem P_smooth : ContDiff ℝ ⊤ P :=
  contDiff_const.clm_comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private noncomputable def shear (r : ℝ) : V →L[ℝ] V :=
  1 + r • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem shear_apply (r : ℝ) (v : V) :
    shear r v = (v.1 + r * v.2, v.2) := by
  rcases v with ⟨v₁,v₂⟩
  simp [shear, smul_eq_mul]

private noncomputable def shearUnits (r : ℝ) : (V →L[ℝ] V)ˣ where
  val := shear r
  inv := shear (-r)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    change shear r (shear (-r) v) = v
    simp [shear_apply]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    change shear (-r) (shear r v) = v
    simp [shear_apply]

private theorem transport_shear (a t : ℝ) :
    kernelTransport P a t = shear (a - t) := by
  apply ContinuousLinearMap.ext
  intro v
  rcases v with ⟨u,v⟩
  unfold kernelTransport projectionTransport
  change P t (P a (u,v)) + ((u,v) - P a (u,v) - P t ((u,v) - P a (u,v))) = _
  apply Prod.ext
  · simp [P_apply, shear_apply]
    ring
  · simp [P_apply, shear_apply]

private theorem centre_window (a t : ℝ) : t ∈ kernelWindow P Set.univ a := by
  refine ⟨mem_univ t, ?_⟩
  change IsUnit (kernelTransport P a t)
  rw [transport_shear]
  exact (shearUnits _).isUnit

private theorem shear_inverse (r : ℝ) :
    (shear r)⁻¹ʳ = shear (-r) :=
  Ring.inverse_unit (shearUnits r)

private noncomputable def H (a b : ℝ) :=
  kernelOverlapHomeomorph P Set.univ a b P_smooth.contDiffOn
    (fun x _ => P_idem x) (mem_univ a) (mem_univ b)

private def w01 (t y : ℝ) : kernelOverlap P Set.univ 0 1 × (P 0).ker :=
  (⟨t,⟨centre_window 0 t,centre_window 1 t⟩⟩,
    ⟨(0,y),by change P 0 (0,y)=0; simp [P_apply]⟩)

private theorem actual_cross_value (t y : ℝ) : ((H 0 1 (w01 t y)).2 : V) = (-y,y) := by
  change (kernelChange P 0 1 (P_idem 1) t (w01 t y).2 : V) = _
  refine (kernelChange_value P Set.univ 0 1 (P_idem 0) (P_idem 1) (fun x _ => P_idem x)
    (x := t) ⟨centre_window 0 t,centre_window 1 t⟩ (w01 t y).2).trans ?_
  change (kernelTransport P 1 t)⁻¹ʳ (kernelTransport P 0 t (0,y)) = _
  rw [transport_shear, transport_shear, shear_inverse]
  simp [shear_apply]
  ring

example (t y : ℝ) : ((H 0 1 (w01 t y)).2 : V) = (-y,y) :=
  actual_cross_value t y

example (t y : ℝ) :
    ((H 0 1).symm
      (⟨t,⟨centre_window 0 t,centre_window 1 t⟩⟩,
        ⟨(-y,y),by change P 1 (-y,y)=0; simp [P_apply]⟩)).2.1 = (0,y) := by
  have eq : H 0 1 (w01 t y) =
      (⟨t,⟨centre_window 0 t,centre_window 1 t⟩⟩,
        ⟨(-y,y),by change P 1 (-y,y)=0; simp [P_apply]⟩) :=
    Prod.ext rfl (Subtype.ext (actual_cross_value t y))
  rw [← eq, (H 0 1).symm_apply_apply]
  rfl

end TwoDifferentKernels

#print axioms kernelCodomainProjection
#print axioms kernelCodomainProjection_eq_of_mem
#print axioms kernelChange
#print axioms kernelChange_value
#print axioms kernelChange_refl
#print axioms kernelChange_cocycle
#print axioms kernelChange_reverse
#print axioms kernelOverlap_isOpen
#print axioms kernelChange_contDiffOn
#print axioms kernelProductChange_contDiffOn
#print axioms kernelOverlapHomeomorph
#print axioms kernelOverlapHomeomorph_apply
#print axioms kernelOverlapHomeomorph_symm_apply
#print axioms kernelOverlapReframe
#print axioms kernelOverlap_chart_same_point
#print axioms kernelOverlap_chart_inverse_formula
#print axioms kernelOverlapHomeomorph_reverse_label
#print axioms kernelOverlapHomeomorph_fibre_cocycle

end Cannas.ActualMovingKernel.OverlapRaw
