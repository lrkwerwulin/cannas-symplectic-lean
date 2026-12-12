import CannasHarness.Chapter11ViterboActualReducedPalaisSmale

/-! Genuine native reduced action with globally Lipschitz
Fréchet derivative and compactness transported from *any*
Palais–Smale proof of its parent action. This transfers the new
nonlinear-tail compactness to the deformation-ready finite reduction,
not only the older linear-asymptotic special case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 420000
noncomputable section
open Set Function Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualReducedLipschitzPS
open Ch11ViterboActualNativeFiniteDimensionalReduction Ch11ViterboActualNativeDualDerivativeLipschitz
  Ch11ViterboActualNativePositiveSpectralSplit Ch11ViterboPositiveSpectralSplit
  Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
  Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
  Ch11ViterboActualNativeComplementMinimizer Ch11ViterboAffineComplementMinimizer
  Ch11ViterboAffineMinimizerLipschitzEnvelope
  Ch11ViterboActualFenchelHamiltonianCorrespondence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

def ActualViterboFrechetPS {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : X→ℝ) : Prop :=
  ∀ g : ℕ→X,Tendsto (fun n=>fderiv ℝ Φ (g n)) atTop (𝓝 0) →
    ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (g∘σ) atTop (𝓝 x) ∧ fderiv ℝ Φ x=0

theorem actual_viterbo_native_reduction_lipschitz_and_ps
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ)))
    (hPS : ActualViterboFrechetPS (actualViterboNativeDualAction J (k:ℝ) T hT
      (actualViterboFenchelDual k H))) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    FiniteDimensional ℝ G ∧ ∃ m : G→W,
      let j : G→X := fun g=>(g:X)+(m g:X)
      let Φ : G→ℝ := Ψ∘j
      ContDiff ℝ 1 Φ ∧ (∃ C : ℝ≥0,LipschitzWith C (fderiv ℝ Φ)) ∧
      ActualViterboFrechetPS Φ ∧ (∀g : G,fderiv ℝ Φ g=0 ↔ fderiv ℝ Ψ (j g)=0) := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let D := fderiv ℝ Ψ
  have hD (u : X) : HasFDerivAt Ψ (D u) u :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hn H p hH hL u).differentiableAt.hasFDerivAt
  obtain ⟨hF,m,hm,hC1,hGap,hPhi,hCrit,_,_⟩ := actual_viterbo_native_fenchel_finite_dimensional_reduction
    J hJ hJi hBk T hT hn H p hH hL he he'
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  letI : FiniteDimensional ℝ G := hF
  letI : CompleteSpace G := G.closed_of_finiteDimensional.completeSpace_coe
  let P : X→L[ℝ]G := G.orthogonalProjectionOnto
  let j : G→X := fun g=>(g:X)+(m g:X)
  let Φ : G→ℝ := Ψ∘j
  let c := actualViterboComplementModulus k L ε
  have hc : 0<c := actual_viterbo_complement_modulus_pos he'
  have hEq (g : G) : fderiv ℝ Φ g=(D (j g)).comp G.subtypeL := (hPhi g).fderiv
  let C : ℝ≥0 := (k-L)⁻¹+‖K‖₊
  let M := viterboMinimizerLipschitzConstant C c hc
  have hJLip : LipschitzWith (‖G.subtypeL‖₊+‖W.subtypeL‖₊*M) j :=
    G.subtypeL.lipschitz.add (W.subtypeL.lipschitz.comp hm)
  have hDLip : LipschitzWith C D := actual_viterbo_native_fenchel_dual_derivative_lipschitz
    J hJ hJi hBk T hT hn H p hH hL
  have hPhiLip : ∃ C' : ℝ≥0,LipschitzWith C' (fderiv ℝ Φ) := by
    let Jb := ‖G.subtypeL‖₊+‖W.subtypeL‖₊*M
    refine ⟨C*Jb*‖G.subtypeL‖₊,LipschitzWith.of_dist_le_mul ?_⟩
    intro g z
    have h1 : ‖j g-j z‖≤(Jb:ℝ)*‖g-z‖ := by
      have he : dist (j g) (j z)=‖j g-j z‖ := dist_eq_norm _ _
      have hd := hJLip.dist_le_mul g z
      rwa [he,dist_eq_norm] at hd
    have h2 := hDLip.dist_le_mul (j g) (j z)
    simp only [dist_eq_norm] at h2 ⊢
    rw [hEq g,hEq z,←ContinuousLinearMap.sub_comp]
    calc
      _≤‖D (j g)-D (j z)‖*‖G.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤((C:ℝ)*((Jb:ℝ)*‖g-z‖))*‖G.subtypeL‖ := mul_le_mul_of_nonneg_right
        (h2.trans (mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg C))) (G.subtypeL.opNorm_nonneg)
      _=_ := by push_cast; ring
  have hM (g : G) (w : W) : Ψ (j g)+c*‖w-m g‖^2≤Ψ ((g:X)+(w:X)) := hGap g w
  have hPj (g : G) : P (j g)=g := by
    change G.orthogonalProjectionOnto ((g:X)+(m g:X))=g
    rw [map_add,G.orthogonalProjectionOnto_mem_subspace_eq_self,
      G.orthogonalProjectionOnto_apply_of_mem_orthogonal (m g).property,add_zero]
  have hW0 (g : G) (w : W) : D (j g) (w:X)=0 := by
    let F := viterboAffineFunction Ψ W (g:X)
    let A := viterboAffineDerivative D W (g:X) (m g)
    have hLocal : IsLocalMin F (m g) := Eventually.of_forall fun v=>
      (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))).trans (hM g v)
    have hDer : HasFDerivAt F A (m g) := viterbo_affine_complement_hasFDerivAt Ψ D hD W (g:X) (m g)
    exact congrArg (fun L : W→L[ℝ]ℝ=>L w) (hLocal.hasFDerivAt_eq_zero hDer)
  have hFactor (g : G) : D (j g)=(fderiv ℝ Φ g).comp P := by
    have hDer : HasFDerivAt Φ ((D (j g)).comp G.subtypeL) g := hPhi g
    rw [hDer.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change D (j g) v=D (j g) ((P v:X))
    have hw : v-((P v:X))∈W := G.sub_starProjection_mem_orthogonal v
    have e := hW0 g ⟨v-((P v:X)),hw⟩
    change D (j g) (v-((P v:X)))=0 at e
    rw [map_sub] at e
    exact sub_eq_zero.mp e
  refine ⟨hF,m,hC1,hPhiLip,?_,hCrit⟩
  intro g hg
  let A : (G→L[ℝ]ℝ)→L[ℝ](X→L[ℝ]ℝ) := (ContinuousLinearMap.compL ℝ X G ℝ).flip P
  have hG : Tendsto (fun n=>D ((j∘g) n)) atTop (𝓝 0) := by
    have h := (A.continuous.continuousAt : ContinuousAt A 0).tendsto.comp hg
    change Tendsto (fun n=>(fderiv ℝ Φ (g n)).comp P) atTop (𝓝 (A 0)) at h
    rw [map_zero] at h
    simpa only [Function.comp_def,hFactor] using h
  obtain ⟨y,σ,hσ,hY,hY0⟩ := hPS (j∘g) hG
  let x := P y
  have hX : Tendsto (g∘σ) atTop (𝓝 x) := by
    have h := (P.continuous.continuousAt : ContinuousAt P y).tendsto.comp hY
    change Tendsto (fun n=>P (j (g (σ n)))) atTop (𝓝 x) at h
    simpa only [hPj,Function.comp_def] using h
  have hjc : Continuous j := hJLip.continuous
  have hEqy : j x=y := tendsto_nhds_unique (hjc.continuousAt.tendsto.comp hX) hY
  refine ⟨x,σ,hσ,hX,(hCrit x).mpr ?_⟩
  change fderiv ℝ Ψ (j x)=0
  rwa [hEqy]

#print axioms actual_viterbo_native_reduction_lipschitz_and_ps
end CannasHarness.Smooth.Ch11ViterboActualReducedLipschitzPS
