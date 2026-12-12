import CannasHarness.Chapter11ViterboActualNativePalaisSmale
import CannasHarness.Chapter11ViterboActualNativeFiniteDimensionalReduction

/-! The actual finite-dimensional C¹ reduction itself satisfies
Palais–Smale. Its full Fréchet derivative factors through the genuine
orthogonal spectral projection because the complement derivative
vanishes on the actual minimizing graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 420000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualReducedPalaisSmale
open Ch11ViterboActualNativePalaisSmale Ch11ViterboActualNativeFiniteDimensionalReduction
open Ch11ViterboActualNativePositiveSpectralSplit Ch11ViterboPositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualNativeComplementMinimizer Ch11ViterboAffineComplementMinimizer
open Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem actual_viterbo_reduced_fenchel_palais_smale
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hnk : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (ell B : ℝ) (hA : (k:ℝ)+ell≠0)
    (hnEll : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠ell*T) (hB : ∀x,‖p x-ell•x‖≤B)
    {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    ∃ m : G→W,
      let j : G→X := fun g=>(g:X)+(m g:X)
      let Φ : G→ℝ := Ψ∘j
      ContDiff ℝ 1 Φ ∧
      (∀g : G, fderiv ℝ Φ g=0 ↔ fderiv ℝ Ψ (j g)=0) ∧
      ∀ g : ℕ→G,Tendsto (fun n=>fderiv ℝ Φ (g n)) atTop (𝓝 0) →
        ∃ x : G,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (g∘σ) atTop (𝓝 x) ∧ fderiv ℝ Φ x=0 ∧
          ActualViterboHamiltonianCurve (fun v=>J (p v)) T (actualViterboPeriodicInverse J (k:ℝ) T (j x)) ∧
          ∀ b : ℝ,Tendsto (fun n=>Φ (g n)) atTop (𝓝 b)→Φ x=b := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let D := fderiv ℝ Ψ
  have hD (u : X) : HasFDerivAt Ψ (D u) u :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hnk H p hH hL u).differentiableAt.hasFDerivAt
  obtain ⟨hF,m,hLp,hC1,hGap,hPhi,hCrit,_⟩ := actual_viterbo_native_fenchel_finite_dimensional_reduction
    J hJ hJi hBk T hT hnk H p hH hL he he'
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  letI : FiniteDimensional ℝ G := hF
  letI : CompleteSpace G := G.closed_of_finiteDimensional.completeSpace_coe
  let P : X→L[ℝ]G := G.orthogonalProjectionOnto
  let j : G→X := fun g=>(g:X)+(m g:X)
  let Φ : G→ℝ := Ψ∘j
  let c := actualViterboComplementModulus k L ε
  have hc : 0<c := actual_viterbo_complement_modulus_pos he'
  have hM (g : G) (w : W) : Ψ (j g)+c*‖w-m g‖^2≤Ψ ((g:X)+(w:X)) := hGap g w
  have hMP (g : G) : P (j g)=g := by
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
    have he := hW0 g ⟨v-((P v:X)),hw⟩
    change D (j g) (v-((P v:X)))=0 at he
    rw [map_sub] at he
    exact sub_eq_zero.mp he
  refine ⟨m,hC1,hCrit,?_⟩
  intro g hg
  let u : ℕ→X := j∘g
  have he (n : ℕ) : D (u n)=(fderiv ℝ Φ (g n)).comp P := hFactor (g n)
  have hU : Tendsto (fun n=>D (u n)) atTop (𝓝 0) := by
    let A : (G→L[ℝ]ℝ)→L[ℝ](X→L[ℝ]ℝ) := (ContinuousLinearMap.compL ℝ X G ℝ).flip P
    have hA := (A.continuous.continuousAt : ContinuousAt A 0).tendsto.comp hg
    change Tendsto (fun n=>(fderiv ℝ Φ (g n)).comp P) atTop (𝓝 (A 0)) at hA
    rw [map_zero] at hA
    simpa only [he] using hA
  obtain ⟨y,σ,hσ,hLim,hY,hOrbit,hLevel⟩ :=
    actual_viterbo_fenchel_native_palais_smale J hJ hJi hBk T hT hnk H p hH hL ell B hA hnEll hB u hU
  let x := P y
  have hLimit : Tendsto (g∘σ) atTop (𝓝 x) := by
    have h := (P.continuous.continuousAt : ContinuousAt P y).tendsto.comp hLim
    change Tendsto (fun n=>P (j (g (σ n)))) atTop (𝓝 x) at h
    simpa only [hMP,Function.comp_def] using h
  have hcJ : Continuous j := G.subtypeL.continuous.add (W.subtypeL.continuous.comp hLp.continuous)
  have hEq : j x=y := tendsto_nhds_unique (hcJ.continuousAt.tendsto.comp hLimit) hLim
  have hCrit' : fderiv ℝ Φ x=0 ↔ D (j x)=0 := hCrit x
  have hc' : fderiv ℝ Φ x=0 := hCrit'.mpr (by rw [hEq]; exact hY)
  refine ⟨x,σ,hσ,hLimit,hc',?_,?_⟩
  · change ActualViterboHamiltonianCurve (fun v=>J (p v)) T
      (actualViterboPeriodicInverse J (k:ℝ) T (j x))
    rw [hEq]
    exact hOrbit
  · intro b hb
    change Ψ (j x)=b
    rw [hEq]
    exact hLevel b hb

#print axioms actual_viterbo_reduced_fenchel_palais_smale
end CannasHarness.Smooth.Ch11ViterboActualReducedPalaisSmale
