import CannasHarness.CodexAIGCChapter30NativeMoserLocalCurve

/-! The actual Moser equation admits one continuous solution map on a
common open neighborhood of initial points and a common local time interval.
No smooth dependence or continuation through the entire strip is asserted. -/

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

section Manifold

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) 1 M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => (ModelWithCorners.tangent 𝓘(ℝ,H))

/-- A genuine vector field smooth at the given point has a continuous
local solution map on one common open neighborhood of initial states
and one common open time interval. The trajectories can be kept in
any prescribed open neighborhood of the chosen point. -/
theorem nativeManifoldActualContinuousLocalFlow
    (v : ∀ x : M, TangentSpace IH x) (p : M) (s : ℝ)
    (hv : ContMDiffAt IH IT 1 (fun q => (⟨q,v q⟩ : TangentBundle IH M)) p)
    (G : Set M) (hG : IsOpen G) (hpG : p ∈ G) :
    ∃ (U : Set M) (r : ℝ) (Φ : M × ℝ → M), IsOpen U ∧ p ∈ U ∧ 0 < r ∧
      ContinuousOn Φ (U ×ˢ Metric.ball s r) ∧
      (∀ q ∈ U, Φ (q,s) = q ∧ IsMIntegralCurveOn (fun t => Φ (q,t)) v (Metric.ball s r)) ∧
      MapsTo Φ (U ×ˢ Metric.ball s r) G := by
  let e := chartAt H p
  let y₀ : H := e p
  let tr := trivializationAt H (TangentSpace IH) p
  let c : M → H := fun q => (tr ⟨q,v q⟩).2
  let w : H → H := c ∘ e.symm
  have hps : p ∈ e.source := mem_chart_source _ _
  have hy₀ : y₀ ∈ e.target := e.map_source hps
  have hcenter : e.symm y₀ = p := e.left_inv hps
  have hc : ContMDiffAt IH IH 1 c p := (Bundle.contMDiffAt_totalSpace.mp hv).2
  have hInv : ContMDiffAt IH IH 1 e.symm y₀ :=
    (contMDiffOn_chart_symm (I := IH) (n := 1) (x := p)).contMDiffAt (e.open_target.mem_nhds hy₀)
  have hw : ContDiffAt ℝ 1 w y₀ := (hc.comp_of_eq hInv hcenter).contDiffAt
  obtain ⟨δ,hδ,a,b,L,K,hb,h⟩ := IsPicardLindelof.of_contDiffAt_one hw
  obtain ⟨f,hf,hfC⟩ := (h s).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let D := Metric.closedBall y₀ (b : ℝ) ×ˢ Set.Icc (s-δ) (s+δ)
  let O := Metric.ball y₀ (b : ℝ) ×ˢ Set.Ioo (s-δ) (s+δ)
  let W := e.target ∩ e.symm ⁻¹' G
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hG
  have hyW : y₀ ∈ W := by
    refine ⟨hy₀,?_⟩
    change e.symm y₀ ∈ G
    rwa [hcenter]
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hsδ : s ∈ Set.Ioo (s-δ) (s+δ) := ⟨by linarith,by linarith⟩
  have hO : O ∈ 𝓝 (y₀,s) :=
    prod_mem_nhds (Metric.ball_mem_nhds _ hbR) (isOpen_Ioo.mem_nhds hsδ)
  have hOD : O ⊆ D := fun _ hq => 
    ⟨Metric.ball_subset_closedBall hq.1,Ioo_subset_Icc_self hq.2⟩
  have hD : D ∈ 𝓝 (y₀,s) := mem_of_superset hO hOD
  have hf₀ : f (y₀,s) = y₀ := (hf y₀ (Metric.mem_closedBall_self hbR.le)).1
  have hF := hfC.continuousAt hD
  have hpre : f ⁻¹' W ∈ 𝓝 (y₀,s) :=
    hF.preimage_mem_nhds (hf₀.symm ▸ hW.mem_nhds hyW)
  obtain ⟨P₀,hP₀,J₀,hJ₀,hsml⟩ := mem_nhds_prod_iff.mp (inter_mem hO hpre)
  obtain ⟨r₀,hr₀,hrb⟩ := Metric.mem_nhds_iff.mp hP₀
  obtain ⟨r,hr,hrt⟩ := Metric.mem_nhds_iff.mp hJ₀
  let J := Metric.ball s r
  let U := e.source ∩ e ⁻¹' Metric.ball y₀ r₀
  have hBox : Metric.ball y₀ r₀ ×ˢ J ⊆ O ∩ f ⁻¹' W :=
    fun _ hz => hsml ⟨hrb hz.1,hrt hz.2⟩
  let Q : M × ℝ → H × ℝ := fun q => (e q.1,q.2)
  let Φ : M × ℝ → M := e.symm ∘ f ∘ Q
  have hQ : MapsTo Q (U ×ˢ J) (O ∩ f ⁻¹' W) :=
    fun q hq => hBox ⟨hq.1.2,hq.2⟩
  have hQD : MapsTo Q (U ×ˢ J) D := fun q hq => hOD (hQ hq).1
  have hQont : ContinuousOn Q (U ×ˢ J) :=
    (e.continuousOn.comp continuous_fst.continuousOn (fun _ hq => hq.1.1)).prodMk
      continuous_snd.continuousOn
  have hφ : ContinuousOn Φ (U ×ˢ J) :=
    e.symm.continuousOn.comp (hfC.comp hQont hQD) (fun _ hq => (hQ hq).2.1)
  have hj : s ∈ J := Metric.mem_ball_self hr
  have hUopen : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
  refine ⟨U,r,Φ,hUopen,⟨hps,Metric.mem_ball_self hr₀⟩,hr,hφ,?_,fun _ hq => (hQ hq).2.2⟩
  intro x hx
  have hxr := (hQD (show (x,s) ∈ U ×ˢ J from ⟨hx,hj⟩)).1
  refine ⟨?_,?_⟩
  · change e.symm (f (e x,s)) = x
    rw [(hf (e x) hxr).1,e.left_inv hx.1]
  · intro t ht
    let y := f (e x,t)
    let z := e.symm y
    have hxt : (x,t) ∈ U ×ˢ J := ⟨hx,ht⟩
    have htOn := (hQ hxt).1.2
    have hy : y ∈ e.target := (hQ hxt).2.1
    have hz : z ∈ e.source := e.map_target hy
    have hz' : z ∈ tr.baseSet := hz
    let B : H →L[ℝ] H := mfderiv IH IH e.symm y
    have hyEq : e z = y := e.right_inv hy
    have hB : (tr.symmL ℝ z : H →L[ℝ] H) = B := by
      rw [TangentBundle.symmL_trivializationAt (I := IH) hz]
      simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm,id_comp,comp_id,range_id,mfderivWithin_univ]
      change (mfderiv IH IH e.symm (e z) : H →L[ℝ] H) = B
      rw [hyEq]
    have hWc : w y = (tr.continuousLinearMapAt ℝ z) (v z) :=
      (tr.continuousLinearMapAt_apply_of_mem ℝ hz' (v z)).symm
    have hBV : B (w y) = v z := by
      rw [← hB,hWc]
      exact tr.symmL_continuousLinearMapAt hz' (v z)
    have hDF : HasDerivAt (fun τ => f (e x,τ)) (w y) t :=
      ((hf (e x) hxr).2 t (Ioo_subset_Icc_self htOn)).hasDerivAt (Icc_mem_nhds htOn.1 htOn.2)
    let vChart : ℝ →L[ℝ] H := (1 : ℝ →L[ℝ] ℝ).smulRight (w y)
    have hC : HasMFDerivAt IR IH (fun τ => f (e x,τ)) t vChart :=
      hDF.hasFDerivAt.hasMFDerivAt
    have hM : HasMFDerivAt IH IH e.symm y B :=
      (((contMDiffOn_chart_symm (I := IH) (n := 1) (x := p)) y hy).contMDiffAt
        (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
        |>.hasMFDerivAt
    have hDer := hM.comp t hC
    have hL : B.comp vChart = ((1 : ℝ →L[ℝ] ℝ).smulRight (v z) : ℝ →L[ℝ] H) := by
      apply ContinuousLinearMap.ext
      intro τ
      change B (τ • w y) = τ • (show H from v z)
      exact (B.map_smul τ (w y)).trans (congrArg (fun b : H => τ • b) hBV)
    have hDer' := (congrArg (fun A : ℝ →L[ℝ] H =>
      HasMFDerivAt IR IH (fun u => Φ (x,u)) t A) hL).mp hDer
    exact hDer'.hasMFDerivWithinAt

end Manifold
private theorem commonFlowSmooth_modelEq {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [CS : ChartedSpace E X]
    (I K : ModelWithCorners ℝ E E) (h : I = K)
    [hI : IsManifold I 1 X] [hK : IsManifold K 1 X] (v : X → E) (x : X) :
    ContMDiffAt I (ModelWithCorners.tangent I) 1
        (fun q => (⟨q,v q⟩ : TangentBundle I X)) x ↔
      ContMDiffAt K (ModelWithCorners.tangent K) 1
        (fun q => (⟨q,v q⟩ : TangentBundle K X)) x := by
  subst K
  rfl

section General

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "IA" => 𝓘(ℝ,ℝ × H)
local notation "IAT" => (ModelWithCorners.tangent 𝓘(ℝ,ℝ × H))

local instance commonMoserProdChart : ChartedSpace (ℝ × H) (ℝ × M) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ H) (ℝ × M))

private theorem commonMoserProjections (A B : Form H M 2) (η : Form H M 1)
    {γ : ℝ → ℝ × M} {t : ℝ}
    (h : HasMFDerivAt IR IP γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (γ t)))) :
    HasDerivAt (fun u => (γ u).1) 1 t ∧
      HasMFDerivAt IR IH (fun u => (γ u).2) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (γ t)).2) := by
  have hF : HasMFDerivAt IP IR (@Prod.fst ℝ M) (γ t) (ContinuousLinearMap.fst ℝ ℝ H) := by
    have hf := (mdifferentiableAt_fst : MDifferentiableAt IP IR (@Prod.fst ℝ M) (γ t)).hasMFDerivAt
    rw [mfderiv_fst] at hf
    exact hf
  have hS : HasMFDerivAt IP IH (@Prod.snd ℝ M) (γ t) (ContinuousLinearMap.snd ℝ ℝ H) := by
    have hs := (mdifferentiableAt_snd : MDifferentiableAt IP IH (@Prod.snd ℝ M) (γ t)).hasMFDerivAt
    rw [mfderiv_snd] at hs
    exact hs
  let V : ℝ × H := nativeMoserAutonomous A B η (γ t)
  let D : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ H).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight V)
  have hm : HasMFDerivAt IR IR (fun u => (γ u).1) t D := hF.comp t h
  have hf : HasFDerivAt (fun u => (γ u).1) D t := hm.hasFDerivAt
  have ht := hf.hasDerivAt
  change HasDerivAt (fun u => (γ u).1) ((1:ℝ) • (1:ℝ)) t at ht
  exact ⟨by simpa only [one_smul] using ht,hS.comp t h⟩

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H]

local instance commonMoserNativeProdManifold :
    IsManifold (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H)) 1 (ℝ × M) := by
  letI : IsManifold 𝓘(ℝ,H) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact IsManifold.prod (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,H)) ℝ M

local instance commonMoserProdManifold : IsManifold 𝓘(ℝ,ℝ × H) 1 (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact commonMoserNativeProdManifold

/-- At a given initial physical time, there is one actual continuous
time-dependent Moser solution map on a common open neighborhood of initial
points and a common open time interval. All its paths solve the actual
equation at every time on the interval and stay in the true nondegenerate locus. -/
theorem nativeMoserContinuousLocalFlow (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (s : ℝ) (p : M) (hp : (s,p) ∈ nativeMoserRegularDomain A B) :
    ∃ (U : Set M) (r : ℝ) (Φ : M × ℝ → M), IsOpen U ∧ p ∈ U ∧ 0 < r ∧
      ContinuousOn Φ (U ×ˢ Metric.ball s r) ∧
      (∀ x ∈ U, Φ (x,s) = x ∧ ∀ t ∈ Metric.ball s r,
        HasMFDerivAt IR IH (fun u => Φ (x,u)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t,Φ (x,t))).2)) ∧
      (∀ x ∈ U, ∀ t ∈ Metric.ball s r, (t,Φ (x,t)) ∈ nativeMoserRegularDomain A B) := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  let v : ∀ q : ℝ × M, TangentSpace IA q := nativeMoserAutonomous A B η
  have hv : ContMDiffAt IA IAT 1
      (fun q => (⟨q,v q⟩ : TangentBundle IA (ℝ × M))) (s,p) := by
    have hm : IA = IP := modelWithCornersSelf_prod
    have heq := commonFlowSmooth_modelEq (E := ℝ × H) (X := ℝ × M)
      (CS := commonMoserProdChart) IP IA hm.symm
      (hI := commonMoserNativeProdManifold) (hK := commonMoserProdManifold)
      (fun q => (show ℝ × H from v q)) (s,p)
    exact heq.mp ((nativeMoserAutonomous_contMDiffAt A B η hA hB hη hp).of_le (by simp))
  obtain ⟨U₀,r,F,hU₀,hp₀,hr,hFc,hFcurve,hFdomain⟩ :=
    nativeManifoldActualContinuousLocalFlow v (s,p) s hv
      (nativeMoserRegularDomain A B) (nativeMoserRegularDomain_isOpen A B hA hB) hp
  let J := Metric.ball s r
  let U := (fun x : M => (s,x)) ⁻¹' U₀
  let Q : M × ℝ → (ℝ × M) × ℝ := fun a => ((s,a.1),a.2)
  let Φ : M × ℝ → M := fun a => (F (Q a)).2
  have hU : IsOpen U := hU₀.preimage (continuous_const.prodMk continuous_id)
  have hQ : Continuous Q := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hQm : MapsTo Q (U ×ˢ J) (U₀ ×ˢ J) := fun _ h => h
  have hΦ : ContinuousOn Φ (U ×ˢ J) := (hFc.comp hQ.continuousOn hQm).snd
  have hJopen : IsOpen J := Metric.isOpen_ball
  have hsJ : s ∈ J := Metric.mem_ball_self hr
  have hsolutions (x : M) (hx : x ∈ U) :
      (∀ t ∈ J, (F ((s,x),t)).1 = t) ∧
      (∀ t ∈ J, HasMFDerivAt IR IH (fun u => Φ (x,u)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t,Φ (x,t))).2)) := by
    let γ : ℝ → ℝ × M := fun t => F ((s,x),t)
    have hi : γ s = (s,x) := (hFcurve (s,x) hx).1
    have hc (t : ℝ) (ht : t ∈ J) : HasMFDerivAt IR IP γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (γ t))) := by
      have h := ((hFcurve (s,x) hx).2 t ht).hasMFDerivAt (hJopen.mem_nhds ht)
      rw [modelWithCornersSelf_prod] at h
      exact h
    have htime (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun u => (γ u).1) 1 t :=
      (commonMoserProjections A B η (hc t ht)).1
    have hd : DifferentiableOn ℝ (fun t => (γ t).1) J :=
      fun t ht => (htime t ht).differentiableAt.differentiableWithinAt
    have he : Set.EqOn (deriv (fun t => (γ t).1)) (deriv (id : ℝ → ℝ)) J := by
      intro t ht
      rw [(htime t ht).deriv,(hasDerivAt_id t).deriv]
    have hEq := hJopen.eqOn_of_deriv_eq (convex_ball s r).isPreconnected hd
      differentiableOn_id he hsJ (congrArg Prod.fst hi)
    refine ⟨hEq,?_⟩
    intro t ht
    have h := (commonMoserProjections A B η (hc t ht)).2
    have hγ : γ t = (t,Φ (x,t)) := Prod.ext (hEq ht) rfl
    change HasMFDerivAt IR IH (fun u => (γ u).2) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t,Φ (x,t))).2)
    rw [← hγ]
    exact h
  refine ⟨U,r,Φ,hU,hp₀,hr,hΦ,?_,?_⟩
  · intro x hx
    exact ⟨congrArg Prod.snd (hFcurve (s,x) hx).1,(hsolutions x hx).2⟩
  · intro x hx t ht
    have h := hFdomain (show ((s,x),t) ∈ U₀ ×ˢ J from ⟨hx,ht⟩)
    have he : F ((s,x),t) = (t,Φ (x,t)) := Prod.ext ((hsolutions x hx).1 t ht) rfl
    rwa [he] at h

end General

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance commonFlowCylinderChart : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance commonFlowCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ) [FiniteDimensional ℝ E]
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ
local notation "IC" => 𝓘(ℝ,E × ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The common continuous local solution map on the literal open
Moser strip, using the canonical relative primitive and including starts
at either endpoint of the closed comparison interval. -/
theorem nativeStripMoserContinuousLocalFlow (A B : Form V S 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hΔ : (B-A).IsSmooth)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) :
    ∃ (U : Set S) (r : ℝ) (Φ : S × ℝ → S), IsOpen U ∧ p ∈ U ∧ 0 < r ∧
      ContinuousOn Φ (U ×ˢ Metric.ball s.val r) ∧
      (∀ x ∈ U, Φ (x,s.val) = x ∧ ∀ t ∈ Metric.ball s.val r,
        HasMFDerivAt IR IC (fun u => Φ (x,u)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (nativeMoserJointSection A B (nativeStripRelativePrimitive ε (B-A)) (t,Φ (x,t))).2)) ∧
      (∀ x ∈ U, ∀ t ∈ Metric.ball s.val r, (t,Φ (x,t)) ∈ nativeMoserRegularDomain A B) :=
  nativeMoserContinuousLocalFlow A B _ hA hB (nativeStripRelativePrimitive_smooth ε _ hΔ)
    s.val p (hND s.val s.property p)

end Strip
end CannasHarness.Smooth.Ch30NativeMoser
