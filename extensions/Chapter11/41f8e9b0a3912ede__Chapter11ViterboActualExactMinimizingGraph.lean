import CannasHarness.Chapter11ViterboActualReducedLipschitzPS

/-! For the same graph on which the complementary minimum is
attained, the dual is globally Lipschitz-derivative and Palais–Smale.
The existential-witness variant does not allow one to independently
choose a second graph for evaluating the sign conditions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 410000
noncomputable section
open Set Function Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualExactMinimizingGraph
open Ch11ViterboActualReducedLipschitzPS Ch11ViterboActualNativeFiniteDimensionalReduction
open Ch11ViterboActualNativeDualDerivativeLipschitz Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualLpEndomorphism Ch11ViterboActualNativeDualAction
open Ch11ViterboActualFenchelConjugate Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboAffineComplementMinimizer Ch11ViterboActualNativeComplementMinimizer

theorem viterbo_known_projected_graph_transfer
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y]
    (Ψ : X→ℝ) (Φ : Y→ℝ) (j : Y→X) (P : X→L[ℝ]Y) (ι : Y→L[ℝ]X)
    (hP : ∀ y,P (j y)=y) {C M : ℝ≥0}
    (hj : LipschitzWith M j) (hΨ : LipschitzWith C (fderiv ℝ Ψ))
    (hD : ∀ y,fderiv ℝ Φ y=(fderiv ℝ Ψ (j y)).comp ι)
    (hF : ∀ y,fderiv ℝ Ψ (j y)=(fderiv ℝ Φ y).comp P)
    (hPS : ActualViterboFrechetPS Ψ) :
    (∃ B : ℝ≥0,LipschitzWith B (fderiv ℝ Φ)) ∧ ActualViterboFrechetPS Φ := by
  let A : (X→L[ℝ]ℝ)→L[ℝ](Y→L[ℝ]ℝ) := (ContinuousLinearMap.compL ℝ Y X ℝ).flip ι
  have he : fderiv ℝ Φ=A∘(fderiv ℝ Ψ)∘j := funext hD
  have hLp : LipschitzWith (‖A‖₊*(C*M)) (A∘(fderiv ℝ Ψ)∘j) :=
    A.lipschitz.comp (hΨ.comp hj)
  refine ⟨⟨_,he.symm ▸ hLp⟩,?_⟩
  intro u hu
  let F : (Y→L[ℝ]ℝ)→L[ℝ](X→L[ℝ]ℝ) := (ContinuousLinearMap.compL ℝ X Y ℝ).flip P
  have h0 : Tendsto (fun n=>fderiv ℝ Ψ ((j∘u) n)) atTop (𝓝 0) := by
    have h := (F.continuous.continuousAt : ContinuousAt F 0).tendsto.comp hu
    change Tendsto (fun n=>(fderiv ℝ Φ (u n)).comp P) atTop (𝓝 (F 0)) at h
    rw [map_zero] at h
    simpa only [Function.comp_def,hF] using h
  obtain ⟨x,σ,hσ,hx,hX⟩ := hPS (j∘u) h0
  let y := P x
  have hy : Tendsto (u∘σ) atTop (𝓝 y) := by
    have h := (P.continuous.continuousAt : ContinuousAt P x).tendsto.comp hx
    change Tendsto (fun n=>P (j (u (σ n)))) atTop (𝓝 y) at h
    simpa only [Function.comp_def,hP] using h
  have hyx : j y=x := tendsto_nhds_unique (hj.continuous.continuousAt.tendsto.comp hy) hx
  refine ⟨y,σ,hσ,hy,?_⟩
  rw [hD y,hyx,hX,ContinuousLinearMap.zero_comp]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem actual_viterbo_transfer_lipschitz_ps_on_given_minimizing_graph
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀a : ℤ,(a:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    ∀ m : G→W, ∀ M : ℝ≥0,LipschitzWith M m →
      let j : G→X := fun g=>(g:X)+(m g:X)
      let Φ : G→ℝ := Ψ∘j
      (∀g : G,∀ w : W, Ψ (j g)≤Ψ ((g:X)+(w:X))) →
      (∀g : G,HasFDerivAt Φ ((fderiv ℝ Ψ (j g)).comp G.subtypeL) g) →
      ActualViterboFrechetPS Ψ →
      (∃ B : ℝ≥0,LipschitzWith B (fderiv ℝ Φ)) ∧ ActualViterboFrechetPS Φ := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  dsimp only
  intro m M hM
  let j : G→X := fun g=>(g:X)+(m g:X)
  let Φ : G→ℝ := Ψ∘j
  intro hMin hD hPS
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  letI : FiniteDimensional ℝ G := (actual_viterbo_native_positive_spectral_split J hJ hJi (k:ℝ) T hT hn he).1
  letI : CompleteSpace G := G.closed_of_finiteDimensional.completeSpace_coe
  let P := G.orthogonalProjectionOnto
  have hP (g : G) : P (j g)=g := by
    change G.orthogonalProjectionOnto ((g:X)+(m g:X))=g
    rw [map_add,G.orthogonalProjectionOnto_mem_subspace_eq_self,
      G.orthogonalProjectionOnto_apply_of_mem_orthogonal (m g).property,add_zero]
  have hj : LipschitzWith (‖G.subtypeL‖₊+‖W.subtypeL‖₊*M) j :=
    G.subtypeL.lipschitz.add (W.subtypeL.lipschitz.comp hM)
  have hΨ := actual_viterbo_native_fenchel_dual_derivative_lipschitz J hJ hJi hBk T hT hn H p hH hL
  have hA (u : X) : HasFDerivAt Ψ (fderiv ℝ Ψ u) u :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hn H p hH hL u).differentiableAt.hasFDerivAt
  have hF (g : G) : fderiv ℝ Ψ (j g)=(fderiv ℝ Φ g).comp P := by
    rw [(hD g).fderiv]
    apply ContinuousLinearMap.ext
    intro x
    change fderiv ℝ Ψ (j g) x=fderiv ℝ Ψ (j g) ((P x:X))
    let w : W := ⟨x-((P x:X)),G.sub_starProjection_mem_orthogonal x⟩
    have hLocal : IsLocalMin (viterboAffineFunction Ψ W (g:X)) (m g) :=
      Eventually.of_forall (hMin g)
    have hDer := viterbo_affine_complement_hasFDerivAt Ψ (fderiv ℝ Ψ) hA W (g:X) (m g)
    have hz := congrArg (fun A : W→L[ℝ]ℝ=>A w) (hLocal.hasFDerivAt_eq_zero hDer)
    change (fderiv ℝ Ψ (j g)) (x-((P x:X)))=0 at hz
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  exact viterbo_known_projected_graph_transfer Ψ Φ j P G.subtypeL hP hj hΨ
    (fun g=>(hD g).fderiv) hF hPS

#print axioms viterbo_known_projected_graph_transfer
#print axioms actual_viterbo_transfer_lipschitz_ps_on_given_minimizing_graph
end CannasHarness.Smooth.Ch11ViterboActualExactMinimizingGraph

