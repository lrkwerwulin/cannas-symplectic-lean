import CannasHarness.CodexAIGCChapter30NativeMoserVector

/-! Joint smoothness on the genuine open nondegenerate domain of the
Cannas Lemma 30.6 Moser equation. The source and target are respectively
the actual time/manifold product and the actual tangent bundle. The
construction does not assert an ODE flow or an original-space collar. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NativeMoser

section Tensor

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The contraction operation is itself a continuous linear
operator from alternating tensors to the Banach-space map space. -/
def nativeMoserContinuousContraction :
    NativeAlt H 2 →L[ℝ] (H →L[ℝ] H →L[ℝ] ℝ) :=
  (nativeOneCovector.postcomp H).comp
    (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := H) (F := ℝ) (n := 1)).toContinuousLinearMap

theorem nativeMoserContinuousContraction_apply (T : NativeAlt H 2) (u v : H) :
    nativeMoserContinuousContraction T u v = T ![u,v] := by
  change nativeOneCovector (T.curryLeft u) v = _
  rw [nativeOneCovector_apply,curryLeft_apply_apply]

/-- Total formula for the signed inverse. Its geometric assertions
are only on the genuine nondegenerate locus. -/
def nativeMoserTensorInverse (T : NativeAlt H 2) (η : NativeAlt H 1) : H :=
  (nativeMoserContinuousContraction T).inverse (-(nativeOneCovector η))

variable [FiniteDimensional ℝ H]

private def moserContinuousEquiv (T : NativeAlt H 2) (hT : nondegenerateTensor T) :
    H ≃L[ℝ] (H →L[ℝ] ℝ) :=
  ((nativeMoserContractionEquiv T hT).trans
       (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := H) (F' := ℝ))).toContinuousLinearEquiv

private theorem moserContinuousEquiv_coe (T : NativeAlt H 2) (hT : nondegenerateTensor T) :
    (moserContinuousEquiv T hT : H →L[ℝ] H →L[ℝ] ℝ) = nativeMoserContinuousContraction T := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem nativeMoserTensorInverse_equation (T : NativeAlt H 2) (hT : nondegenerateTensor T)
    (η : NativeAlt H 1) (v : H) :
    T ![nativeMoserTensorInverse T η,v] = -η ![v] := by
  let e := moserContinuousEquiv T hT
  have hv : nativeMoserTensorInverse T η = e.symm (-(nativeOneCovector η)) := by
    unfold nativeMoserTensorInverse
    rw [← moserContinuousEquiv_coe T hT,ContinuousLinearMap.inverse_equiv]
    rfl
  rw [hv,← nativeMoserContinuousContraction_apply,← moserContinuousEquiv_coe T hT]
  change e (e.symm (-(nativeOneCovector η))) v = _
  rw [e.apply_symm_apply]
  change -(nativeOneCovector η v) = _
  rw [nativeOneCovector_apply]

theorem nativeMoserTensorInverse_eq_solve (T : NativeAlt H 2) (hT : nondegenerateTensor T)
    (η : NativeAlt H 1) :
    nativeMoserTensorInverse T η = nativeMoserTensorSolve T hT η :=
  nativeMoserTensorSolve_unique T hT η _ (nativeMoserTensorInverse_equation T hT η)

/-- The real solution is jointly smooth in arbitrary smooth tensor
and covector parameters wherever the alternating tensor is nondegenerate.
This uses genuine Banach-space inversion, not a differentiability hypothesis
on a chosen family of inverses. -/
theorem nativeMoserTensorInverse_contDiffWithinAt {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {U : Set Q} {q : Q}
    (T : Q → NativeAlt H 2) (η : Q → NativeAlt H 1)
    (hT : ContDiffWithinAt ℝ ∞ T U q) (hη : ContDiffWithinAt ℝ ∞ η U q)
    (hND : nondegenerateTensor (T q)) :
    ContDiffWithinAt ℝ ∞ (fun w => nativeMoserTensorInverse (T w) (η w)) U q := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  let C := nativeMoserContinuousContraction (H := H)
  let f : Q → (H →L[ℝ] H →L[ℝ] ℝ) := (⇑C) ∘ T
  have hc : ContDiffWithinAt ℝ ∞ f U q :=
    (C.contDiff.contDiffAt).comp_contDiffWithinAt q hT
  let G : (H →L[ℝ] H →L[ℝ] ℝ) → ((H →L[ℝ] ℝ) →L[ℝ] H) := ContinuousLinearMap.inverse
  have hi : ContDiffAt ℝ ∞ G (f q) := by
    change ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (nativeMoserContinuousContraction (T q))
    rw [← moserContinuousEquiv_coe (T q) hND]
    exact contDiffAt_map_inverse _
  have hR : ContDiffWithinAt ℝ ∞ (G ∘ f) U q := hi.comp_contDiffWithinAt q hc
  have hC : ContDiffWithinAt ℝ ∞
      (fun w => -(nativeOneCovector (η w))) U q :=
    ((nativeOneCovector.contDiff.contDiffAt).comp_contDiffWithinAt q hη).neg
  exact hR.clm_apply hC

end Tensor

section Manifold

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "IT" => (ModelWithCorners.tangent 𝓘(ℝ,H))

/-- Genuine open nondegenerate domain after smoothness of the inputs
is supplied. Its time factor is ordinary real time. -/
def nativeMoserRegularDomain (A B : Form H M 2) : Set (ℝ × M) :=
  {q | nondegenerateTensor (show NativeAlt H 2 from nativeAffineTwoForms A B q.1 q.2)}

/-- Actual section into the true tangent bundle. Outside the
nondegenerate domain this is simply the total analytic formula,
with no claim that it solves the equation there. -/
def nativeMoserJointSection (A B : Form H M 2) (η : Form H M 1) :
    ℝ × M → TangentBundle IH M :=
  fun q => ⟨q.2,nativeMoserTensorInverse (H := H) (nativeAffineTwoForms A B q.1 q.2) (η q.2)⟩

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H]

private def chartMoserTensors (A B : Form H M 2) (p : M) (q : ℝ × H) : NativeAlt H 2 :=
  (1-q.1) • Form.inChart A p q.2 + q.1 • Form.inChart B p q.2

omit [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] in
private theorem chartMoserTensors_eq (A B : Form H M 2) (p : M) (q : ℝ × H) :
    chartMoserTensors A B p q = Form.inChart (nativeAffineTwoForms A B q.1) p q.2 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- The actual nondegenerate time-point domain is open. -/
theorem nativeMoserRegularDomain_isOpen (A B : Form H M 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    IsOpen (nativeMoserRegularDomain A B) :=
  nativeAffineTwoForms_nondegenerate_isOpen A B hA hB

omit [FiniteDimensional ℝ H] in
private theorem chartMoserTensor_nondeg (A B : Form H M 2) (p : M) (s : ℝ) (y : H)
    (hy : y ∈ (chartAt H p).target)
    (hQ : (s,(chartAt H p).symm y) ∈ nativeMoserRegularDomain A B) :
    nondegenerateTensor (chartMoserTensors A B p (s,y)) := by
  let D : H ≃L[ℝ] H := (mdifferentiable_chart (I := IH) p).symm.mfderiv hy
  let Q : NativeAlt H 2 := nativeAffineTwoForms A B s ((chartAt H p).symm y)
  have hND : nondegenerateTensor Q := hQ
  have he (u v : H) : chartMoserTensors A B p (s,y) ![u,v] = Q ![D u,D v] := by
    rw [chartMoserTensors_eq]
    change Q ((D : H → H) ∘ ![u,v]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  intro u hu
  apply D.injective
  rw [D.map_zero]
  apply hND (D u)
  intro v
  obtain ⟨w,rfl⟩ := D.surjective v
  exact (he u w).symm.trans (hu w)

private theorem chartMoserVector_correct (A B : Form H M 2) (η : Form H M 1)
    (p : M) (q : ℝ × M) (hp : q.2 ∈ (chartAt H p).source)
    (hq : q ∈ nativeMoserRegularDomain A B) :
    (trivializationAt H (TangentSpace IH) p (nativeMoserJointSection A B η q)).2 =
      nativeMoserTensorInverse (chartMoserTensors A B p (q.1,(chartAt H p) q.2))
        (Form.inChart η p ((chartAt H p) q.2)) := by
  let e := chartAt H p
  let y := e q.2
  have hy : y ∈ e.target := e.map_source hp
  have he : e.symm y = q.2 := e.left_inv hp
  let D : H ≃L[ℝ] H := (mdifferentiable_chart (I := IH) p).symm.mfderiv hy
  let C : NativeAlt H 2 := chartMoserTensors A B p (q.1,y)
  let B₁ : NativeAlt H 1 := Form.inChart η p y
  let Q : NativeAlt H 2 := nativeAffineTwoForms A B q.1 q.2
  let L : NativeAlt H 1 := η q.2
  let J := nativeMoserTensorInverse C B₁
  let Y := nativeMoserTensorInverse Q L
  have hQ : nondegenerateTensor Q := hq
  have hC : nondegenerateTensor C :=
    chartMoserTensor_nondeg A B p q.1 y hy (by rwa [he])
  have hh (u v : H) : C ![u,v] = Q ![D u,D v] := by
    unfold C
    rw [chartMoserTensors_eq]
    change (nativeAffineTwoForms A B q.1 (e.symm y)) ((D : H → H) ∘ ![u,v]) = _
    rw [he]
    change Q ((D : H → H) ∘ ![u,v]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have hη (v : H) : B₁ ![v] = L ![D v] := by
    change η (e.symm y) ((D : H → H) ∘ ![v]) = _
    rw [he]
    change L ((D : H → H) ∘ ![v]) = _
    congr 1
    funext i
    fin_cases i
    rfl
  have hDY : D J = Y := by
    rw [show Y = nativeMoserTensorSolve Q hQ L from nativeMoserTensorInverse_eq_solve Q hQ L]
    apply nativeMoserTensorSolve_unique
    intro v
    obtain ⟨w,rfl⟩ := D.surjective v
    have h := nativeMoserTensorInverse_equation C hC B₁ w
    change C ![J,w] = -B₁ ![w] at h
    rwa [hh,hη] at h
  let tr := trivializationAt H (TangentSpace IH) p
  have hp' : q.2 ∈ tr.baseSet := hp
  have hS : (tr.symmL ℝ q.2 : H →L[ℝ] H) = (D : H →L[ℝ] H) := by
    rw [TangentBundle.symmL_trivializationAt (I := IH) hp]
    simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_comp,comp_id,range_id,mfderivWithin_univ]
    rfl
  have htr : (tr.continuousLinearMapAt ℝ q.2) Y = (tr ⟨q.2,Y⟩).2 :=
    tr.continuousLinearMapAt_apply_of_mem ℝ hp' Y
  change (tr ⟨q.2,Y⟩).2 = J
  rw [← htr,← hDY]
  change (tr.continuousLinearMapAt ℝ q.2) ((D : H →L[ℝ] H) J) = J
  rw [← hS]
  exact tr.continuousLinearMapAt_symmL hp' J

/-- The section is genuinely jointly smooth as a map from actual time
and manifold into the actual tangent bundle at each nondegenerate point.
The only inverse used in its local coordinates is the smooth inverse
of an invertible continuous linear map. -/
theorem nativeMoserJointSection_contMDiffOn (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth) :
    ContMDiffOn IP IT ∞ (nativeMoserJointSection A B η) (nativeMoserRegularDomain A B) := by
  intro q hq
  let p := q.2
  let e := chartAt H p
  let U := (Set.univ : Set ℝ) ×ˢ e.target
  let C := chartMoserTensors A B p
  let L := fun w : ℝ × H => Form.inChart η p w.2
  let F := fun w => nativeMoserTensorInverse (C w) (L w)
  let u := fun w : ℝ × M => (w.1,e w.2)
  have hs : p ∈ e.source := mem_chart_source _ _
  have ht : u q ∈ U := ⟨mem_univ _, e.map_source hs⟩
  have hmap : MapsTo (@Prod.snd ℝ H) U e.target := fun _ hw => hw.2
  have hC : ContDiffOn ℝ ∞ C U := by
    have hcA := (hA p).comp contDiff_snd.contDiffOn hmap
    have hcB := (hB p).comp contDiff_snd.contDiffOn hmap
    have hfst : ContDiff ℝ ∞ (@Prod.fst ℝ H) := contDiff_fst
    have hScale : ContDiff ℝ ∞ (fun w : ℝ × H => 1-w.1) := contDiff_const.sub hfst
    exact (hScale.contDiffOn.smul hcA).add (hfst.contDiffOn.smul hcB)
  have hL : ContDiffOn ℝ ∞ L U :=
    (hη p).comp contDiff_snd.contDiffOn hmap
  have hND : nondegenerateTensor (C (u q)) :=
    chartMoserTensor_nondeg A B p q.1 (e p) ht.2 (by
      change (q.1,e.symm (e p)) ∈ nativeMoserRegularDomain A B
      rw [e.left_inv hs]
      exact hq)
  have hU : IsOpen U := isOpen_univ.prod e.open_target
  have hF : ContDiffAt ℝ ∞ F (u q) :=
    (nativeMoserTensorInverse_contDiffWithinAt C L (hC _ ht) (hL _ ht) hND).contDiffAt
      (hU.mem_nhds ht)
  have hu : ContMDiffAt IP 𝓘(ℝ,ℝ × H) ∞ u q := by
    have heS : ContMDiffAt IH IH ∞ e p :=
      (contMDiffOn_chart (I := IH) (n := ∞) (x := p)).contMDiffAt (e.open_source.mem_nhds hs)
    have hcomp : ContMDiffAt IP IH ∞ (fun w : ℝ × M => e w.2) q :=
      heS.comp q contMDiffAt_snd
    exact (contMDiffAt_fst : ContMDiffAt IP IR ∞ (@Prod.fst ℝ M) q).prodMk_space hcomp
  have hFu : ContMDiffAt IP IH ∞ (F ∘ u) q := hF.contMDiffAt.comp q hu
  have hOpen : IsOpen (nativeMoserRegularDomain A B) :=
    nativeMoserRegularDomain_isOpen A B hA hB
  have hs' : {w : ℝ × M | w.2 ∈ e.source} ∈ 𝓝 q :=
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)
  have heq : (fun w => (trivializationAt H (TangentSpace IH) p
        (nativeMoserJointSection A B η w)).2) =ᶠ[𝓝 q] F ∘ u := by
    filter_upwards [hs', hOpen.mem_nhds hq] with w hw hNDw
    exact chartMoserVector_correct A B η p w hw hNDw
  have hfield : ContMDiffAt IP IT ∞ (nativeMoserJointSection A B η) q :=
    Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_snd,hFu.congr_of_eventuallyEq heq⟩
  exact hfield.contMDiffWithinAt

/-- Smoothness also holds in an actual open real-time neighborhood of
each nondegenerate point, not just along the relative time interval. -/
theorem nativeMoserJointSection_contMDiffAt (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {q : ℝ × M} (hq : q ∈ nativeMoserRegularDomain A B) :
    ContMDiffAt IP IT ∞ (nativeMoserJointSection A B η) q :=
  (nativeMoserJointSection_contMDiffOn A B η hA hB hη q hq).contMDiffAt
    ((nativeMoserRegularDomain_isOpen A B hA hB).mem_nhds hq)

end Manifold

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance smoothMoserCylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance smoothMoserCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ) [FiniteDimensional ℝ E]
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ
local notation "IC" => 𝓘(ℝ,E × ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E × ℝ))

/-- Joint smoothness for the actual relative-primitive Moser solution
on its open nondegenerate locus in real time times the actual strip. -/
theorem nativeStripMoserJointSection_contMDiffOn (A B : Form V S 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hΔ : (B-A).IsSmooth) :
    ContMDiffOn IP (ModelWithCorners.tangent IC) ∞
      (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)))
      (nativeMoserRegularDomain A B) :=
  nativeMoserJointSection_contMDiffOn A B _ hA hB (nativeStripRelativePrimitive_smooth ε _ hΔ)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- At every point of the closed time interval this smooth solution
agrees with the previously proved actual pointwise section. -/
theorem nativeStripMoserJointSection_eq_pointwise (A B : Form V S 2)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) :
    (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (s.val,p)).2 =
      nativeStripMoserVector ε A B hND s p :=
  nativeMoserTensorInverse_eq_solve (H := V) _ (hND s.val s.property p) _

/-- The entire closed time interval lies in the open region of joint
smoothness when the affine forms are nondegenerate throughout it. -/
theorem nativeStripMoserJointSection_contMDiffOn_interval (A B : Form V S 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hΔ : (B-A).IsSmooth)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p)) :
    ContMDiffOn IP (ModelWithCorners.tangent IC) ∞
      (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)))
      {q | q.1 ∈ Set.Icc (0:ℝ) 1} :=
  (nativeStripMoserJointSection_contMDiffOn ε A B hA hB hΔ).mono
    (fun q hq => hND q.1 hq q.2)

end Strip

end CannasHarness.Smooth.Ch30NativeMoser
