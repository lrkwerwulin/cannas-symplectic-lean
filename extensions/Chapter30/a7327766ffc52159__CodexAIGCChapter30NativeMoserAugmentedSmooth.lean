import CannasHarness.CodexAIGCChapter30NativeMoserCompactTime
import CannasHarness.CodexAIGCChapter30NativeMoserChartSmoothing

/-! The same true previously constructed Moser phase patch has a
smooth germ in initial phase and elapsed time at elapsed zero. This
is not formation of a new assumed smooth flow. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeMoser

section ManifoldTransfer

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [FiniteDimensional ℝ E]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IET" => (ModelWithCorners.tangent 𝓘(ℝ,E))
local notation "IER" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℝ))

/-- An actual continuous autonomous local family on a manifold has
a jointly smooth zero-elapsed germ, when its actual vector field is
smooth on the indicated open neighborhood. The proof passes to one
genuine fixed chart and tangent-bundle trivialization and transforms
the actual differential equation back, not only its values. -/
theorem nativeManifoldActualIntegralFamily_contMDiffAt_zero
    (v : ∀ z : X, TangentSpace IE z) (p : X) (G U : Set X) (r : ℝ)
    (F : X × ℝ → X) (hG : IsOpen G) (hpG : p ∈ G)
    (hv : ContMDiffOn IE IET ∞ (fun q => (⟨q,v q⟩ : TangentBundle IE X)) G)
    (hU : IsOpen U) (hpU : p ∈ U) (hr : 0 < r)
    (hF : ContinuousAt F (p,0))
    (hSol : ∀ q ∈ U, F (q,0) = q ∧
      IsMIntegralCurveOn (I := IE) (fun u => F (q,u)) v (Metric.ball 0 r)) :
    ContMDiffAt IER IE ∞ F (p,0) := by
  let e := chartAt E p
  let y₀ : E := e p
  let S : X → TangentBundle IE X := fun z => ⟨z,v z⟩
  let tr := trivializationAt E (TangentSpace IE) p
  let c : X → E := fun z => (tr (S z)).2
  let w : E → E := c ∘ e.symm
  let V := e.target ∩ e.symm ⁻¹' U
  let W := e.target ∩ e.symm ⁻¹' G
  let J := Metric.ball (0:ℝ) r
  let Q : E × ℝ → X × ℝ := fun z => (e.symm z.1,z.2)
  let Y : E × ℝ → X := F ∘ Q
  let f : E × ℝ → E := e ∘ Y
  have hpE : p ∈ e.source := mem_chart_source E p
  have hyE : y₀ ∈ e.target := e.map_source hpE
  have heInv : e.symm y₀ = p := e.left_inv hpE
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hU
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hG
  have hyV : y₀ ∈ V := ⟨hyE,by change e.symm y₀ ∈ U; rwa [heInv]⟩
  have hyW : y₀ ∈ W := ⟨hyE,by change e.symm y₀ ∈ G; rwa [heInv]⟩
  have hJ : IsOpen J := Metric.isOpen_ball
  have h0J : (0:ℝ) ∈ J := Metric.mem_ball_self hr
  have hFp : F (p,0) = p := (hSol p hpU).1
  have hQp : Q (y₀,0) = (p,0) := Prod.ext heInv rfl
  have hQ : ContinuousAt Q (y₀,0) := by
    have he : ContinuousAt e.symm y₀ :=
      (e.symm.continuousOn y₀ hyE).continuousAt (e.open_target.mem_nhds hyE)
    have hIn : ContinuousAt (fun z : E × ℝ => e.symm z.1) (y₀,0) :=
      ContinuousAt.comp (f := Prod.fst) (x := (y₀,0)) he continuous_fst.continuousAt
    exact hIn.prodMk continuous_snd.continuousAt
  have hYp : Y (y₀,0) = p := by change F (Q (y₀,0)) = p; rw [hQp,hFp]
  have hY : ContinuousAt Y (y₀,0) := by
    have hh : ContinuousAt F (Q (y₀,0)) := hQp.symm ▸ hF
    exact hh.comp hQ
  have hf : ContinuousAt f (y₀,0) := by
    have he : ContinuousAt e (Y (y₀,0)) := by
      rw [hYp]
      exact (e.continuousOn p hpE).continuousAt (e.open_source.mem_nhds hpE)
    exact he.comp hY
  have hw : ContDiffOn ℝ ∞ w W := by
    intro y hy
    let z := e.symm y
    have hzE : z ∈ e.source := e.map_target hy.1
    have hzG : z ∈ G := hy.2
    have hztr : S z ∈ tr.source := hzE
    have hSz : ContMDiffAt IE IET ∞ S z :=
      (hv z hzG).contMDiffAt (hG.mem_nhds hzG)
    have hc : ContMDiffAt IE IE ∞ c z :=
      ((Bundle.Trivialization.contMDiffAt_iff (e := tr) hztr).mp hSz).2
    have he : ContMDiffAt IE IE ∞ e.symm y :=
      ((contMDiffOn_chart_symm (I := IE) (n := ∞) (x := p)) y hy.1).contMDiffAt
        (e.open_target.mem_nhds hy.1)
    exact ((hc.comp y he).contDiffAt).contDiffWithinAt

  let D := (V ×ˢ J) ∩ Y ⁻¹' e.source
  have hDp : D ∈ 𝓝 (y₀,0) := by
    have hYsrc : Y ⁻¹' e.source ∈ 𝓝 (y₀,0) :=
      hY (e.open_source.mem_nhds (hYp.symm ▸ hpE))
    exact inter_mem ((hV.prod hJ).mem_nhds ⟨hyV,h0J⟩) hYsrc
  obtain ⟨δ,hδ,hδD⟩ := Metric.mem_nhds_iff.mp hDp
  have hEq : ∀ᶠ a in 𝓝 (y₀,(0:ℝ)), f (a.1,0) = a.1 ∧
      ∀ t ∈ Set.uIcc (0:ℝ) a.2,
        HasDerivAt (fun u => f (a.1,u)) (w (f (a.1,t))) t := by
    filter_upwards [Metric.ball_mem_nhds (y₀,(0:ℝ)) hδ] with a ha
    have haD := hδD ha
    have haV : a.1 ∈ V := haD.1.1
    have hzU : e.symm a.1 ∈ U := haV.2
    refine ⟨?_,?_⟩
    · change e (F (e.symm a.1,0)) = a.1
      rw [(hSol _ hzU).1,e.right_inv haV.1]
    intro t ht
    have habs : |t| ≤ |a.2| := by
      by_cases h : 0 ≤ a.2
      · rw [Set.uIcc_of_le h] at ht
        rw [abs_of_nonneg h,abs_of_nonneg ht.1]
        exact ht.2
      · have h' : a.2 ≤ 0 := le_of_not_ge h
        rw [Set.uIcc_of_ge h'] at ht
        rw [abs_of_nonpos h',abs_of_nonpos ht.2]
        exact neg_le_neg ht.1
    have hds : dist (a.1,t) (y₀,0) ≤ dist a (y₀,0) := by
      simp only [Prod.dist_eq]
      apply max_le_max le_rfl
      simpa only [Real.dist_eq,sub_zero] using habs
    have htD := hδD (Metric.mem_ball.mpr (hds.trans_lt (Metric.mem_ball.mp ha)))
    have htJ : t ∈ J := htD.1.2
    let γ : ℝ → X := fun u => F (e.symm a.1,u)
    let z := γ t
    have hzE : z ∈ e.source := htD.2
    let L : TangentSpace IE z →L[ℝ] E := tr.continuousLinearMapAt ℝ z
    have hL : L = mfderiv IE IE e z := by
      have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) (x₀ := p) hzE
      simpa only [L,tr,e,extChartAt_coe,modelWithCornersSelf_coe,id_comp] using h
    have hE' : HasMFDerivAt IE IE e z L := by
      rw [hL]
      have hh : ContMDiffAt IE IE ∞ e z :=
        ((contMDiffOn_chart (I := IE) (n := ∞) (x := p)) z hzE).contMDiffAt
          (e.open_source.mem_nhds hzE)
      exact (hh.mdifferentiableAt (by simp)).hasMFDerivAt
    have hγ : HasMFDerivAt IR IE γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v z)) :=
      ((hSol _ hzU).2 t htJ).hasMFDerivAt (hJ.mem_nhds htJ)
    let D : ℝ →L[ℝ] E := L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (v z))
    have hm : HasMFDerivAt IR IE (fun u => f (a.1,u)) t D := hE'.comp t hγ
    have hf' : HasFDerivAt (fun u => f (a.1,u)) D t := hm.hasFDerivAt
    have hd := hf'.hasDerivAt
    have heqw : L (v z) = w (f (a.1,t)) := by
      change L (v z) = c (e.symm (e z))
      rw [e.left_inv hzE]
      exact tr.continuousLinearMapAt_apply_of_mem ℝ hzE (v z)
    change HasDerivAt (fun u => f (a.1,u)) (L ((1:ℝ) • v z)) t at hd
    simpa only [one_smul,heqw] using hd

  have hfSmooth : ContMDiffAt 𝓘(ℝ,E×ℝ) IE ∞ f (y₀,0) :=
    (nativeChartActualContinuousIVPGerm_contDiffAt w W hW hw f y₀ hyW hf hEq).contMDiffAt
  let k : X × ℝ → E × ℝ := fun b => (e b.1,b.2)
  have hk : ContMDiffAt IER 𝓘(ℝ,E×ℝ) ∞ k (p,0) := by
    have hE : ContMDiffAt IE IE ∞ e p :=
      ((contMDiffOn_chart (I := IE) (n := ∞) (x := p)) p hpE).contMDiffAt
        (e.open_source.mem_nhds hpE)
    have hk1 : ContMDiffAt IER IE ∞ (fun b : X × ℝ => e b.1) (p,0) :=
      hE.comp (p,0) contMDiffAt_fst
    exact hk1.prodMk_space contMDiffAt_snd
  have hyChart : f (k (p,0)) = y₀ := by change e (Y (y₀,0)) = y₀; rw [hYp]
  have hsInv : ContMDiffAt IE IE ∞ e.symm y₀ :=
    ((contMDiffOn_chart_symm (I := IE) (n := ∞) (x := p)) y₀ hyE).contMDiffAt
      (e.open_target.mem_nhds hyE)
  have hfk : ContMDiffAt IER IE ∞ (f ∘ k) (p,0) := hfSmooth.comp (p,0) hk
  have hOut : ContMDiffAt IER IE ∞ (e.symm ∘ (f ∘ k)) (p,0) := hsInv.comp_of_eq hfk hyChart
  apply hOut.congr_of_eventuallyEq
  have hE₁ : Prod.fst ⁻¹' e.source ∈ 𝓝 (p,(0:ℝ)) :=
    continuous_fst.continuousAt (e.open_source.mem_nhds hpE)
  have hE₂ : F ⁻¹' e.source ∈ 𝓝 (p,(0:ℝ)) :=
    hF (e.open_source.mem_nhds (hFp.symm ▸ hpE))
  filter_upwards [hE₁,hE₂] with b hb1 hb2
  have hb : b.1 ∈ e.source := hb1
  have hb' : F b ∈ e.source := hb2
  change F b = e.symm (e (F (e.symm (e b.1),b.2)))
  rw [e.left_inv hb]
  exact (e.left_inv hb').symm

end ManifoldTransfer

section MoserPatch

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H))
local notation "IA" => 𝓘(ℝ,ℝ × H)
local notation "IAT" => (ModelWithCorners.tangent 𝓘(ℝ,ℝ × H))

namespace NativeMoserRelativePatch

variable {A B : Form H M 2} {η : Form H M 1}

/-- The original relative patch augmented by its literal physical time. -/
def augmentedEval (P : NativeMoserRelativePatch A B η) (a : (ℝ × M) × ℝ) : ℝ × M :=
  (a.1.1+a.2,P.eval a)

/-- The true phase evaluation of the original patch remains on the
actual regular locus and satisfies the literal augmented field. -/
theorem augmentedEval_actual (P : NativeMoserRelativePatch A B η)
    {q : ℝ × M} (hq : q ∈ P.source) {u : ℝ} (hu : u ∈ Metric.ball 0 P.radius) :
    HasMFDerivAt IR IP (fun z => P.augmentedEval (q,z)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (P.augmentedEval (q,u)))) ∧
    P.augmentedEval (q,u) ∈ nativeMoserRegularDomain A B := by
  let t := q.1+u
  have ht : t ∈ Metric.ball q.1 P.radius := by
    simpa only [Metric.mem_ball,Real.dist_eq,t,add_sub_cancel_left,sub_zero] using hu
  have htu : t-q.1 = u := by unfold t; ring
  have hpair : (t,P.eval (q,t-q.1)) = P.augmentedEval (q,u) :=
    Prod.ext rfl (congrArg (fun d => P.eval (q,d)) htu)
  have h := P.solves q hq t ht
  have hT : HasMFDerivAt IR IR (fun z : ℝ => q.1+z) u (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_add q.1).hasMFDerivAt
  let Y : H := (nativeMoserJointSection A B η (P.augmentedEval (q,u))).2
  let L : ℝ →L[ℝ] H := (1 : ℝ →L[ℝ] ℝ).smulRight Y
  have hSpre : HasMFDerivAt IR IH (fun s => P.eval (q,s-q.1)) t L := by
    have hD := h.1
    change HasMFDerivAt IR IH (fun s => P.eval (q,s-q.1)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (nativeMoserJointSection A B η (t,P.eval (q,t-q.1))).2) at hD
    rwa [hpair] at hD
  have hSraw : HasMFDerivAt IR IH
      ((fun s : ℝ => P.eval (q,s-q.1)) ∘ fun z : ℝ => q.1+z) u
      (L.comp (ContinuousLinearMap.id ℝ ℝ)) := hSpre.comp u hT
  have he : ((fun s : ℝ => P.eval (q,s-q.1)) ∘ fun z : ℝ => q.1+z) =
      (fun z : ℝ => P.eval (q,z)) := by
    funext z
    simp only [Function.comp_apply,add_sub_cancel_left]
  rw [he] at hSraw
  have hCL : L.comp (ContinuousLinearMap.id ℝ ℝ) = L := by
    apply ContinuousLinearMap.ext
    intro a
    rfl
  have hS' := (congrArg (fun D : ℝ →L[ℝ] H =>
    HasMFDerivAt IR IH (fun z : ℝ => P.eval (q,z)) u D) hCL).mp hSraw
  have hProd := hT.prodMk hS' 
  have hd : (ContinuousLinearMap.id ℝ ℝ).prod L =
      (1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserAutonomous A B η (P.augmentedEval (q,u))) := by
    apply ContinuousLinearMap.ext
    intro a
    change (a,a • Y) = (a • (1:ℝ),a • Y)
    rw [smul_eq_mul,mul_one]
  have hreg := h.2
  change (t,P.eval (q,t-q.1)) ∈ nativeMoserRegularDomain A B at hreg
  rw [hpair] at hreg
  exact ⟨(congrArg (fun K : ℝ →L[ℝ] ℝ×H => HasMFDerivAt IR IP
    (fun z => P.augmentedEval (q,z)) u K) hd).mp hProd,hreg⟩

end NativeMoserRelativePatch
end MoserPatch

end CannasHarness.Smooth.Ch30NativeMoser
