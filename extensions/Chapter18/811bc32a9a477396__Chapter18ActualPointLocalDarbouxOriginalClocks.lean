import CannasHarness.Chapter18ActualPointLocalHamiltonianEndpoint
import CannasHarness.Chapter18ActualPointLocalSectionPhase
import CannasHarness.Chapter18ActualCompactBandPeriodTranslationSymplectic

/-! Pointwise action–angle/Darboux statement. At any genuine regular
point the original integrals themselves are the real action
coordinates, and the angular variables are local real flow times
after a smooth choice of phase origin. This chart is not a product
over an entire noncompact leaf, a global angular torus, or any
assertion about clocks outside their maximal domains. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06RiemannianCoordinates

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "Z" => ((Fin n→ℝ)×(Fin n→ℝ))
local notation "IZ" => 𝓘(ℝ,((Fin n→ℝ)×(Fin n→ℝ)))

private theorem actualPointCanonical_eval_nondegenerate (w : Z)
    (h : ∀ v : Z, (∑ i : Fin n, (w.2 i*v.1 i-v.2 i*w.1 i))=0) : w=0 := by
  classical
  have hSingle (a : Y) (i : Fin n) :
      (∑ j : Fin n, (Pi.single i (1:ℝ) : Y) j*a j)=a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  apply Prod.ext
  · funext i
    have h1 := h (0,Pi.single i 1)
    change (∑ j : Fin n, (w.2 j*(0:Y) j-(Pi.single i (1:ℝ):Y) j*w.1 j))=0 at h1
    have hh : w.1 i=0 := by
      simpa only [Pi.zero_apply,mul_zero,zero_sub,Finset.sum_neg_distrib,hSingle,neg_eq_zero] using h1
    exact hh
  · funext i
    have h2 := h (Pi.single i 1,0)
    change (∑ j : Fin n, (w.2 j*(Pi.single i (1:ℝ):Y) j-(0:Y) j*w.1 j))=0 at h2
    have hh : w.2 i=0 := by
      simpa only [Pi.zero_apply,zero_mul,sub_zero,mul_comm (w.2 _),hSingle] using h2
    exact hh

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem actualPointLocalEndpoint_phaseGauge_eval
    (σ : Y→M) (A : Opens Y) (hσ : ContMDiffOn IY IM ∞ σ A)
    (hSec : ∀ b∈A, actualJointIntegralMap H.f (σ b)=b)
    (γ : Y→Y) {B : Set Y} (hB : IsOpen B) (hγ : ContDiffOn ℝ ∞ γ B)
    (hExt : ∀ b∈B, ∀ u v : Y,
      (∑ i : Fin n, (fderiv ℝ (fun x=>γ x i) b u*v i -
        fderiv ℝ (fun x=>γ x i) b v*u i)) =
        - Form.eval₂ (Form.pullback (E:=Y) (F:=E) σ H.form.form) b u v)
    (z : Z) (hz : z.1∈B) (hz' : actualBaseTimeShift γ z∈H.actualPointLocalJointDomain σ A)
    (u v : Z) :
    Form.eval₂ (Form.pullback (E:=Z) (F:=E) (H.actualPointLocalJointEndpoint σ ∘ actualBaseTimeShift γ)
      H.form.form) z u v = ∑ i : Fin n, (u.2 i*v.1 i-v.2 i*u.1 i) := by
  let T := actualBaseTimeShift γ
  let F := H.actualPointLocalJointEndpoint σ
  let L : Y→L[ℝ]Y := fderiv ℝ γ z.1
  have hD : DifferentiableAt ℝ γ z.1 := ((hγ.contDiffAt (hB.mem_nhds hz))).differentiableAt (by simp)
  have hT := (actualBaseTimeShift_hasFDerivAt γ z hD).hasMFDerivAt
  have hU := H.actualPointLocalJointEndpoint_smooth_domain σ A hσ
  have hF : MDifferentiableAt IZ IM F (T z) :=
    ((hU.2 _ hz').contMDiffAt (hU.1.mem_nhds hz')).mdifferentiableAt (by simp)
  have he := actualCompactPeriod_pullback_chain_at (E:=Z) (F:=Z) (G:=E)
    T F H.form.form z hT.mdifferentiableAt hF
  have hForm := congrArg (fun w : Z[⋀^Fin 2]→L[ℝ]ℝ => w ![u,v]) he
  refine hForm.trans ?_
  change Form.eval₂ (Form.pullback (E:=Z) (F:=Z) T
    (Form.pullback (E:=Z) (F:=E) F H.form.form)) z u v=_
  rw [actualCompactPeriod_pullback_eval₂]
  change Form.eval₂ (Form.pullback (E:=Z) (F:=E) F H.form.form) (T z)
    (mfderiv IZ IZ T z u) (mfderiv IZ IZ T z v)=_
  rw [actualBaseTimeShift_mfderiv_apply γ z u hD,actualBaseTimeShift_mfderiv_apply γ z v hD]
  rw [H.actualPointLocalJointEndpoint_pullback_eval σ A hσ hSec (T z) hz']
  change Form.eval₂ (Form.pullback (E:=Y) (F:=E) σ H.form.form) z.1 u.1 v.1 +
    (∑ i : Fin n, ((u.2+L u.1) i*v.1 i-(v.2+L v.1) i*u.1 i))=_
  have hSum : (∑ i : Fin n, ((u.2+L u.1) i*v.1 i-(v.2+L v.1) i*u.1 i)) =
      (∑ i : Fin n, (u.2 i*v.1 i-v.2 i*u.1 i)) +
      (∑ i : Fin n, (L u.1 i*v.1 i-L v.1 i*u.1 i)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  have hγCoord (i : Fin n) (x : Y) :
      fderiv ℝ (fun b=>γ b i) z.1 x=L x i :=
    DFunLike.congr_fun ((ContinuousLinearMap.proj (R:=ℝ) i : Y→L[ℝ]ℝ).hasFDerivAt.comp
      z.1 hD.hasFDerivAt).fderiv x
  have hC := hExt z.1 hz u.1 v.1
  simp only [hγCoord] at hC
  rw [hSum,hC]
  ring

/-- True ambient Darboux chart at one original regular point.
Its first coordinates are the original commuting integrals, and
its real angular variables use only admissible original clocks.
The ambient map and its smooth inverse are actual partial diffeomorphisms. -/
theorem actual_regular_point_darboux_original_integrals (p : M)
    (hdim : Module.finrank ℝ E=2*n)
    (hR : Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p)) :
    let c := actualJointIntegralMap H.f p
    ∃ r > (0:ℝ), ∃ σ : Y→M, ∃ γ : Y→Y,
      ContMDiffOn IY IM ∞ σ (Metric.ball c r) ∧ σ c=p ∧
      ContDiffOn ℝ ∞ γ (Metric.ball c r) ∧ γ c=0 ∧
      (∀ b∈Metric.ball c r, actualJointIntegralMap H.f (σ b)=b) ∧
      ∃ e : PartialDiffeomorph IZ IM Z M ∞,
        (c,0)∈e.source ∧ e (c,0)=p ∧ e.source⊆Prod.fst⁻¹' Metric.ball c r ∧
        (∀ z∈e.source, H.actualAmbientJointEndpointAdmissible (z.2+γ z.1) (σ z.1) ∧
          e z=H.actualAmbientJointEndpoint (z.2+γ z.1) (σ z.1) ∧
          actualJointIntegralMap H.f (e z)=z.1) ∧
        ∀ z∈e.source,
          (show Z[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E:=Z) (F:=E) (e : Z→M) H.form.form z)=
            ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i) := by
  let f := actualJointIntegralMap H.f
  let c := f p
  obtain ⟨A,hc,σ,hσ,hσc,hσF⟩ := H.actualPointLocal_original_integral_section p hdim hR
  obtain ⟨r,hr,hBA,γ,hγ,hγ0,hExt⟩ := actualPointLocalSection_original_phase H.form A.isOpen hc σ hσ
  let B := Metric.ball c r
  let V : Set Z := Prod.fst ⁻¹' B
  let U₀ := H.actualPointLocalJointDomain σ A
  let T := actualBaseTimeShift γ
  let F := H.actualPointLocalJointEndpoint σ
  let U := V ∩ T ⁻¹' U₀
  let G := F ∘ T
  have hV : IsOpen V := Metric.isOpen_ball.preimage continuous_fst
  have hF := H.actualPointLocalJointEndpoint_smooth_domain σ A hσ
  have hT : ContMDiffOn IZ IZ ∞ T V := by
    apply contMDiffOn_iff_contDiffOn.mpr
    have h₁ : ContDiffOn ℝ ∞ (Prod.fst : Z→Y) V :=
      (ContinuousLinearMap.fst ℝ Y Y).contDiff.contDiffOn
    have h₂ : ContDiffOn ℝ ∞ (Prod.snd : Z→Y) V :=
      (ContinuousLinearMap.snd ℝ Y Y).contDiff.contDiffOn
    exact h₁.prodMk (h₂.add (hγ.comp h₁ (fun _ hx => hx)))
  have hU : IsOpen U := hT.continuousOn.isOpen_inter_preimage hV hF.1
  have hG : ContMDiffOn IZ IM ∞ G U :=
    hF.2.comp (hT.mono inter_subset_left) inter_subset_right
  let z₀ : Z := (c,0)
  have hT0 : T z₀=z₀ := Prod.ext rfl (by change (0:Y)+γ c=0; rw [hγ0,add_zero])
  have hz₀ : z₀∈U := by
    refine ⟨Metric.mem_ball_self hr,?_⟩
    change T z₀∈U₀
    rw [hT0]
    exact ⟨hc,(H.actualAmbientJointEndpointAdmissible_zero (σ c)).1⟩
  have hG0 : G z₀=p := by
    change F (T z₀)=p
    rw [hT0]
    exact (H.actualAmbientJointEndpointAdmissible_zero (σ c)).2.trans hσc
  have hCanon (z : Z) (hz : z∈U) (u v : Z) :
      Form.eval₂ (Form.pullback (E:=Z) (F:=E) G H.form.form) z u v =
        ∑ i : Fin n, (u.2 i*v.1 i-v.2 i*u.1 i) :=
    H.actualPointLocalEndpoint_phaseGauge_eval σ A hσ hσF γ Metric.isOpen_ball hγ hExt
      z hz.1 hz.2 u v
  let L : Z→L[ℝ]E := mfderiv IZ IM G z₀
  have hInj : Injective L := by
    intro u v huv
    have hZ : L (u-v)=0 := by rw [map_sub,huv,sub_self]
    have hz (w : Z) : (∑ i : Fin n, ((u-v).2 i*w.1 i-w.2 i*(u-v).1 i))=0 := by
      rw [←hCanon z₀ hz₀ (u-v) w,actualCompactPeriod_pullback_eval₂]
      let Ω : E[⋀^Fin 2]→L[ℝ]ℝ := H.form.form (G z₀)
      change Ω ![L (u-v),L w]=0
      rw [hZ]
      have h := realTwoTensor_add_first Ω (0:E) 0 (L w)
      rw [zero_add] at h
      linarith
    exact sub_eq_zero.mp (actualPointCanonical_eval_nondegenerate (u-v) hz)
  have hDim : Module.finrank ℝ Z=Module.finrank ℝ E := by simp [Module.finrank_prod,hdim,two_mul]
  have hSurj : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim (f:=L.toLinearMap)).mp hInj
  let iso := (LinearEquiv.ofBijective L.toLinearMap ⟨hInj,hSurj⟩).toContinuousLinearEquiv
  have hIso : L.IsInvertible := ⟨iso,rfl⟩
  have hM : MDifferentiableAt IZ IM G z₀ :=
    ((hG z₀ hz₀).contMDiffAt (hU.mem_nhds hz₀)).mdifferentiableAt (by simp)
  have hDif : IsLocalDiffeomorphAt IZ IM ∞ G z₀ := by
    apply real_manifold_localDiffeomorph_from_chart G hU hG hz₀
    have hEq : L=fderiv ℝ (writtenInExtChartAt IZ IM z₀ G) (extChartAt IZ z₀ z₀) := by
      have hRng : range (IZ : Z→Z)=univ := by simp
      simp only [L,mfderiv,hM,if_pos,hRng,fderivWithin_univ]
    rwa [hEq] at hIso
  obtain ⟨e₀,he₀,hEq⟩ := hDif
  let ev := e₀.toOpenPartialHomeomorph.restrOpen U hU
  let e : PartialDiffeomorph IZ IM Z M ∞ :=
    ⟨ev.toPartialEquiv,ev.open_source,ev.open_target,e₀.contMDiffOn.mono inter_subset_left,
      e₀.symm.contMDiffOn.mono inter_subset_left⟩
  have he (z : Z) (hz : z∈e.source) : e z=G z := (hEq hz.1).symm
  have h0e : z₀∈e.source := ⟨he₀,hz₀⟩
  refine ⟨r,hr,σ,γ,hσ.mono hBA,hσc,hγ,hγ0,fun b hb => hσF b (hBA hb),
    e,h0e,(he _ h0e).trans hG0,(fun _ hz => hz.2.1),?_,?_⟩
  · intro z hz
    have hTz : T z∈H.actualPointLocalJointDomain σ A := hz.2.2
    exact ⟨hTz.2,he z hz,(congrArg f (he z hz)).trans
      (H.actualPointLocalJointEndpoint_integral_law σ A hσF (T z) hTz)⟩
  · intro z hz
    have hE : (e : Z→M) =ᶠ[𝓝 z] G :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz) he
    let P : Z[⋀^Fin 2]→L[ℝ]ℝ := Form.pullback (E:=Z) (F:=E) G H.form.form z
    let Q : Z[⋀^Fin 2]→L[ℝ]ℝ :=
      ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i)
    have hTens : P=Q := by
      apply realTwoTensor_ext_pair (V:=Z)
      intro u v
      change Form.eval₂ (Form.pullback (E:=Z) (F:=E) G H.form.form) z u v =
        (∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i)) ![u,v]
      rw [hCanon z hz.2 u v,ContinuousAlternatingMap.sum_apply]
      exact Finset.sum_congr rfl (fun i _ =>
        (realCovectorWedge_eval (actualTimeCoordinateCLM i) (actualBaseCoordinateCLM i) u v).symm)
    exact (actualCompactPeriod_pullback_germ (E:=Z) (F:=E) z hE H.form.form).trans hTens

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualPointLocalEndpoint_phaseGauge_eval
#print axioms ActualJointHamiltonianData.actual_regular_point_darboux_original_integrals
end CannasHarness.Smooth.Ch18JointRegular
