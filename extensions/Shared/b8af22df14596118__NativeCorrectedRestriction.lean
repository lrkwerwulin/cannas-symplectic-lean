import CannasHarness.ActualMomentMultiplier
import CannasHarness.CorrectedJointPartialLevel
import CannasHarness.RechartedRestrictedHessian

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace Filter
open scoped Manifold ContDiff BigOperators Topology

namespace CannasHarness.Smooth.Ch27NativeCorrectedRestriction

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualMomentMultiplier
open Ch27CorrectedJointPartialLevel Ch27RechartedRestrictedHessian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- On the true fixed partial moment level, the original centered scalar
is the actual restriction of the corrected height in the same chart.
Its Hessian is the pullback of the unique nondegenerate normal block. -/
theorem native_corrected_restriction_hessian {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (L : E →L[ℝ] (I → ℝ)),
      HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) →
      Surjective L →
      (∀ v ∈ L.ker, fderiv ℝ (componentInChart μ X p) (chartAt E p p) v = 0) →
      ∃ a : I → ℝ, let Z := X - ∑ i, a i • Y i
        let D := fderiv ℝ (fundamentalInChart ψ Z p) (chartAt E p p)
        let K := D.ker
        let N := D.toLinearMap.range
        ∃ κ : OpenPartialHomeomorph M (K × N),
          p ∈ κ.source ∧ κ p = 0 ∧
          let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
          let h : K × N → ℝ := fun y ↦ μ (κ.symm y) Z
          let S := (fderiv ℝ f 0).ker
          ∃ e : OpenPartialHomeomorph (K × N) (K × N),
            e.source ⊆ κ.target ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
            ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
            (∀ y ∈ e.source, (f y = f 0 ↔ e y ∈ S) ∧ (e y).2 = y.2) ∧
            let θ : S → M := fun v ↦ κ.symm (e.symm v.val)
            let g : S → ℝ := h ∘ e.symm ∘ S.subtypeL
            let pullback := fun B : N →L[ℝ] N →L[ℝ] ℝ ↦ ∀ v w : S,
              B v.val.2 w.val.2 = fderiv ℝ (fderiv ℝ g) 0 v w
            (θ 0 = p) ∧
            (∀ v : S, v.val ∈ e.target →
              (∀ i, μ (θ v) (Y i) = μ p (Y i)) ∧
                g v - g 0 = μ (θ v) X - μ p X) ∧
            fderiv ℝ (fderiv ℝ (fun v : S ↦ μ (θ v) X)) 0 =
              fderiv ℝ (fderiv ℝ g) 0 ∧
            ContDiffAt ℝ 2 g 0 ∧ Surjective (fun v : S ↦ v.val.2) ∧
            (∃! B, pullback B) ∧
            ∀ B, pullback B →
              (∀ x y : N, B x y = fderiv ℝ (fderiv ℝ h) 0 (0,x) (0,y)) ∧
              (∀ x y : N, B x y = B y x) ∧ Function.Injective B := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p L hL hsur hcrit
  obtain ⟨a,heq,κ,hκp,hκ0,_,hκi,hd,hc⟩ :=
    corrected_regular_partial_level_normal_chart n ψ w μ hm hψ X Y p L hL hsur hcrit
  let Z := X - ∑ i, a i • Y i
  let D := fderiv ℝ (fundamentalInChart ψ Z p) (chartAt E p p)
  let K := D.ker
  let N := D.toLinearMap.range
  let f : K × N → I → ℝ := fun y i ↦ μ (κ.symm y) (Y i)
  let h : K × N → ℝ := fun y ↦ μ (κ.symm y) Z
  have hs : ContDiffOn ℝ ∞ h κ.target := by
    let ev : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Z
    have hmZ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q : M ↦ μ q Z) :=
      ev.contDiff.contMDiff.comp hm.smooth
    exact (hmZ.comp_contMDiffOn hκi).contDiffOn
  have hh : ContDiffOn ℝ 2 h κ.target :=
    hs.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨e,hes,he,he0,hfe,hie,_,hl,hg,hp,hB,hsB⟩ :=
    actual_recharted_level_hessian f h κ.target _ κ.open_target hh hd hc
  let S := (fderiv ℝ f 0).ker
  let θ : S → M := fun v ↦ κ.symm (e.symm v.val)
  let g : S → ℝ := h ∘ e.symm ∘ S.subtypeL
  have heinv : e.symm (0 : K × N) = 0 :=
    (congrArg e.symm he0).symm.trans (e.left_inv he)
  have hκinv : κ.symm (0 : K × N) = p :=
    (congrArg κ.symm hκ0).symm.trans (κ.left_inv hκp)
  have hθ : θ 0 = p := by
    change κ.symm (e.symm 0) = p
    rw [heinv,hκinv]
  have hcent (v : S) (hv : v.val ∈ e.target) :
      (∀ i, μ (θ v) (Y i) = μ p (Y i)) ∧
        g v - g 0 = μ (θ v) X - μ p X := by
    have hmem : e.symm v.val ∈ e.source := e.map_target hv
    have hq : f (e.symm v.val) = f 0 := by
      apply ((hl _ hmem).1).2
      rw [e.right_inv hv]
      exact v.property
    have hYi (i : I) : μ (κ.symm (e.symm v.val)) (Y i) = μ p (Y i) := by
      have ht := congrFun hq i
      change μ (κ.symm (e.symm v.val)) (Y i) = μ (κ.symm 0) (Y i) at ht
      rw [hκinv] at ht
      exact ht
    refine ⟨hYi,?_⟩
    change μ (κ.symm (e.symm v.val)) Z - μ (κ.symm (e.symm 0)) Z =
      μ (κ.symm (e.symm v.val)) X - μ p X
    rw [heinv,hκinv]
    exact heq _ hYi

  let G : S → ℝ := fun v ↦ μ (θ v) X
  have htar : (0 : K × N) ∈ e.target := he0 ▸ e.map_source he
  have ht : Tendsto S.subtypeL (𝓝 (0 : S)) (𝓝 (0 : K × N)) := by
    have ha : Tendsto S.subtypeL (𝓝 (0 : S)) (𝓝 (S.subtypeL (0 : S))) :=
      S.subtypeL.continuous.continuousAt
    simpa only [map_zero] using ha
  have hG : G =ᶠ[𝓝 (0 : S)] (fun v ↦ g v + (G 0 - g 0)) := by
    filter_upwards [ht.eventually (e.open_target.mem_nhds htar)] with v hv
    have hh := (hcent v hv).2
    change S.subtypeL v ∈ e.target at hv
    change g v - g 0 = μ (θ v) X - μ p X at hh
    have h0 : G 0 = μ p X := congrArg (fun q : M ↦ μ q X) hθ
    change G v = g v + (G 0 - g 0)
    change g v - g 0 = G v - μ p X at hh
    rw [h0]
    linarith
  have hGd : fderiv ℝ G =ᶠ[𝓝 (0 : S)] fderiv ℝ g := by
    filter_upwards [hG.fderiv (𝕜 := ℝ)] with v hv
    simpa only [fderiv_add_const] using hv
  exact ⟨a,κ,hκp,hκ0,e,hes,he,he0,hfe,hie,fun y hy ↦
    ⟨(hl y hy).1,(hl y hy).2.1⟩,hθ,hcent,hGd.fderiv_eq,hg,hp,hB,hsB⟩

end CannasHarness.Smooth.Ch27NativeCorrectedRestriction
