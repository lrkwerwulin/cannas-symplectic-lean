import CannasHarness.Chapter18PendulumAngularFiber

/-! Actual angular trivialization of the native cotangent bundle of the circle.
The generic cotangent-coordinate lemmas below are narrowly rederived from the
historical contact-annihilator argument; the circle diffeomorphism is new.
No smoothness of the final inverse map is supplied as a premise. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumAngularSmooth
open Ch26TorusTranslation Ch18PendulumAngularFiber

private def conjMulIm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))

theorem circle_coe_smooth :
    ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

theorem angleForm_smooth : angleForm.IsSmooth := by
  intro p
  let e := chartAt C p
  let f : C → ℂ := fun y => (e.symm y : ℂ)
  have hf : ContDiffOn ℝ ∞ f e.target :=
    (circle_coe_smooth.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ,C)))).contDiffOn
  let L := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := C) (F := ℝ) (0 : Fin 1)
  have hcoeff : ContDiffOn ℝ ∞
      (fun y => (conjMulIm (f y)).comp (fderiv ℝ f y)) e.target :=
    (conjMulIm.contDiff.comp_contDiffOn hf).clm_comp
      (hf.fderiv_of_isOpen e.open_target (by simp))
  have hg : ContDiffOn ℝ ∞
      (fun y => L ((conjMulIm (f y)).comp (fderiv ℝ f y))) e.target :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hcoeff
  apply hg.congr
  intro y hy
  have hchart : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,C) ∞ e.symm y :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,C)) y hy).contMDiffAt
      (e.open_target.mem_nhds hy)
  have hd := mfderiv_comp y (circle_coe_smooth.mdifferentiableAt (by simp))
    (hchart.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  apply ContinuousAlternatingMap.ext
  intro v
  change conjMulIm (f y) _ = conjMulIm (f y) _
  congr 1
  exact (congrArg (fun A : C →L[ℝ] ℂ => A (v 0)) hd).symm

/-- Fiber coordinate in the original native Hom-bundle chart. -/
def coordinateCovector (a : Circle) (p : P) : C →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates C (TangentSpace 𝓘(ℝ,C)) ℝ
    (Bundle.Trivial Circle ℝ) a p.proj a p.proj p.snd

private abbrev fromAlt :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := C) (F := ℝ) (0 : Fin 1)).symm

theorem coordinateCovector_section (a x : Circle)
    (hx : x ∈ (chartAt C a).source) :
    coordinateCovector a (cotangentSection angleForm x) =
      fromAlt (Form.inChart angleForm a (chartAt C a x)) := by
  have hd : (trivializationAt C (TangentSpace 𝓘(ℝ,C)) a).symmL ℝ x =
      mfderiv 𝓘(ℝ,C) 𝓘(ℝ,C) (chartAt C a).symm (chartAt C a x) := by
    simpa only [extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, mfderivWithin_univ,
      Function.comp_id, Function.id_comp] using
      (TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ,C)) hx)
  change (ContinuousLinearMap.inCoordinates C (TangentSpace 𝓘(ℝ,C)) ℝ
    (Bundle.Trivial Circle ℝ) a x a x (angularCovector x)) = _
  rw [ContinuousLinearMap.inCoordinates, hd]
  have hc : (chartAt C a).symm (chartAt C a x) = x := (chartAt C a).left_inv hx
  apply ContinuousLinearMap.ext
  intro u
  change (Bundle.Trivial.trivialization Circle ℝ).continuousLinearMapAt ℝ x
    (angularCovector x (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,C) (chartAt C a).symm
      (chartAt C a x) u)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  change angleForm x (fun _ ↦ mfderiv 𝓘(ℝ,C) 𝓘(ℝ,C) (chartAt C a).symm
    (chartAt C a x) u) =
    angleForm ((chartAt C a).symm (chartAt C a x))
      (fun _ ↦ mfderiv 𝓘(ℝ,C) 𝓘(ℝ,C) (chartAt C a).symm (chartAt C a x) u)
  rw [hc]

theorem angularSection_smooth :
    ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,CotangentModel C) ∞ (cotangentSection angleForm) := by
  intro p
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (IB := 𝓘(ℝ,C)) (IM := 𝓘(ℝ,C))
    (n := ∞) (cotangentSection angleForm) (x₀ := p)).mpr ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,C →L[ℝ] ℝ) ∞
    (fun q ↦ coordinateCovector p (cotangentSection angleForm q)) p
  have hcp : p ∈ (chartAt C p).source := mem_chart_source C p
  have hct : (chartAt C p) p ∈ (chartAt C p).target := (chartAt C p).map_source hcp
  have h1 : ContDiffAt ℝ ∞ (Form.inChart angleForm p) (chartAt C p p) :=
    (angleForm_smooth p _ hct).contDiffAt ((chartAt C p).open_target.mem_nhds hct)
  have h2 : ContDiff ℝ ∞ fromAlt := fromAlt.toContinuousLinearEquiv.contDiff
  have hchart := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,C)) (n := ∞) p) hcp
  have hh := ((h2.contDiffAt.comp _ h1).contMDiffAt).comp p hchart
  apply hh.congr_of_eventuallyEq
  filter_upwards [(chartAt C p).open_source.mem_nhds hcp] with q hq
  exact coordinateCovector_section p q hq

theorem coordinateCovector_smul (a p : Circle) (t : ℝ) (η : CotangentFiber C Circle p) :
    coordinateCovector a (⟨p, t • η⟩ : P) =
      t • coordinateCovector a (⟨p, η⟩ : P) := by
  apply ContinuousLinearMap.ext
  intro u
  simp [coordinateCovector, ContinuousLinearMap.inCoordinates]

theorem coordinateCovector_section_ne_zero (p : Circle) :
    coordinateCovector p (cotangentSection angleForm p) ≠ 0 := by
  have ht : p ∈ (trivializationAt C (TangentSpace 𝓘(ℝ,C)) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source C p
  have htr : p ∈ (trivializationAt ℝ (Bundle.Trivial Circle ℝ) p).baseSet :=
    mem_baseSet_trivializationAt _ _ _
  intro h
  have hh : ContinuousLinearMap.inCoordinates C (TangentSpace 𝓘(ℝ,C)) ℝ
      (Bundle.Trivial Circle ℝ) p p p p (angularCovector p) = 0 := h
  rw [ContinuousLinearMap.inCoordinates_eq ht htr] at hh
  let e := (trivializationAt C (TangentSpace 𝓘(ℝ,C)) p).continuousLinearEquivAt ℝ p ht
  let e' := (trivializationAt ℝ (Bundle.Trivial Circle ℝ) p).continuousLinearEquivAt ℝ p htr
  have he := DFunLike.congr_fun hh (e (angularVelocity p))
  change e' (angularCovector p (e.symm (e (angularVelocity p)))) = 0 at he
  rw [e.symm_apply_apply, angularCovector_velocity] at he
  have h10 : (1 : ℝ) = 0 := e'.injective (he.trans e'.map_zero.symm)
  norm_num at h10

theorem fromCylinder_smooth :
    ContMDiff 𝓘(ℝ,QM) 𝓘(ℝ,CotangentModel C) ∞ fromCylinder := by
  intro x
  rw [modelWithCornersSelf_prod]
  have hp : ContMDiffAt 𝓘(ℝ,QM) 𝓘(ℝ,C) ∞ (@Prod.fst Circle ℝ) x := by
    rw [modelWithCornersSelf_prod]; exact contMDiffAt_fst
  have ht : ContMDiffAt 𝓘(ℝ,QM) 𝓘(ℝ,ℝ) ∞ (@Prod.snd Circle ℝ) x := by
    rw [modelWithCornersSelf_prod]; exact contMDiffAt_snd
  refine (contMDiffAt_hom_bundle (IB := 𝓘(ℝ,C)) (IM := 𝓘(ℝ,QM))
    (n := ∞) fromCylinder (x₀ := x)).mpr ⟨hp, ?_⟩
  change ContMDiffAt 𝓘(ℝ,QM) 𝓘(ℝ,C →L[ℝ] ℝ) ∞
    (fun y ↦ coordinateCovector x.1 (fromCylinder y)) x
  have hsec := angularSection_smooth x.1
  rw [modelWithCornersSelf_prod] at hsec
  have hc : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,C →L[ℝ] ℝ) ∞
      (fun q ↦ coordinateCovector x.1 (cotangentSection angleForm q)) x.1 :=
    ((contMDiffAt_hom_bundle (IB := 𝓘(ℝ,C)) (IM := 𝓘(ℝ,C))
      (n := ∞) (cotangentSection angleForm) (x₀ := x.1)).mp hsec).2
  apply (ht.smul (hc.comp x hp)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y ↦
    coordinateCovector_smul x.1 y.1 y.2 (angularCovector y.1)

/-- The scalar coordinate is proved smooth in the original cotangent charts,
by a local ratio with a provably nonzero angular-section coefficient. -/
theorem angularCovectorValue_smooth :
    ContMDiff 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) ∞ Ch18Simple.angularCovectorValue := by
  intro z
  have hsec := angularSection_smooth z.proj
  rw [modelWithCornersSelf_prod] at hsec
  have hc : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,C →L[ℝ] ℝ) ∞
      (fun q ↦ coordinateCovector z.proj (cotangentSection angleForm q)) z.proj :=
    ((contMDiffAt_hom_bundle (IB := 𝓘(ℝ,C)) (IM := 𝓘(ℝ,C))
      (n := ∞) (cotangentSection angleForm) (x₀ := z.proj)).mp hsec).2
  obtain ⟨w,hw⟩ : ∃ w : C, coordinateCovector z.proj
      (cotangentSection angleForm z.proj) w ≠ 0 := by
    by_contra! h
    exact coordinateCovector_section_ne_zero z.proj (ContinuousLinearMap.ext h)
  have hid : ContMDiffAt 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,CotangentModel C) ∞
      (fun p : P => p) z := contMDiffAt_id
  rw [modelWithCornersSelf_prod] at hid
  have hn : ContMDiffAt 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) ∞
      (fun p : P => coordinateCovector z.proj p w) z := by
    have hh := ((contMDiffAt_hom_bundle (IB := 𝓘(ℝ,C))
      (IM := 𝓘(ℝ,CotangentModel C)) (n := ∞) (fun p : P => p) (x₀ := z)).mp hid).2
    exact hh.clm_apply contMDiffAt_const
  have hproj : ContMDiffAt 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,C) ∞
      (fun p : P => p.proj) z := by
    rw [modelWithCornersSelf_prod]
    exact contMDiffAt_proj (CotangentFiber C Circle)
  have hd := (hc.comp z hproj).clm_apply (contMDiffAt_const (c := w))
  have hi0 : ContDiffAt ℝ ∞ (fun r : ℝ => r⁻¹)
      (coordinateCovector z.proj (cotangentSection angleForm z.proj) w) :=
    contDiffAt_id.inv hw
  have hi := hi0.comp_contMDiffAt
    (f := fun p : P => coordinateCovector z.proj (cotangentSection angleForm p.proj) w)
    (x := z) hd
  have hratio : ContMDiffAt 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) ∞
      (fun p : P => coordinateCovector z.proj p w /
        coordinateCovector z.proj (cotangentSection angleForm p.proj) w) z := by
    apply (hn.smul hi).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun p => div_eq_mul_inv _ _
  apply hratio.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne hw] with p hp
  have hdecomp := fromCylinder_toCylinder p
  have he := congrArg (fun y : P => coordinateCovector z.proj y w) hdecomp
  have he' : Ch18Simple.angularCovectorValue p *
      coordinateCovector z.proj (cotangentSection angleForm p.proj) w =
      coordinateCovector z.proj p w := by
    change coordinateCovector z.proj
      (⟨p.proj,Ch18Simple.angularCovectorValue p • angularCovector p.proj⟩ : P) w = _ at he
    rw [coordinateCovector_smul] at he
    exact he
  exact (eq_div_iff hp).2 he'

theorem toCylinder_smooth :
    ContMDiff 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,QM) ∞ toCylinder := by
  rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := C) (F := ℝ)]
  have hp : ContMDiff 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,C) ∞ (fun p : P => p.proj) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_proj (CotangentFiber C Circle)
  exact hp.prodMk angularCovectorValue_smooth

/-- The equivalence acts on the actual native cotangent bundle, not an alias
of the coordinate plane. Both directions are genuinely C∞. -/
def angularCylinderDiffeomorph : P ≃ₘ⟮𝓘(ℝ,CotangentModel C),𝓘(ℝ,QM)⟯ Q where
  toEquiv := angularCylinderEquiv
  contMDiff_toFun := toCylinder_smooth
  contMDiff_invFun := fromCylinder_smooth

#print axioms angleForm_smooth
#print axioms angularSection_smooth
#print axioms fromCylinder_smooth
#print axioms angularCovectorValue_smooth
#print axioms toCylinder_smooth
#print axioms angularCylinderDiffeomorph
end CannasHarness.Smooth.Ch18PendulumAngularSmooth
