import CannasHarness.Chapter30ActualNormalizedGroupCurvature
import CannasHarness.Chapter30ActualBookTorusBandHamiltonian

/-! Construct the genuine normalized smooth invariant family on the
original whole regular level and prove that its actual exterior
curvature is invariant and horizontal in every native Lie direction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27NativeMomentRegularity Ch30ActualCircleCoupling
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Y" => I→ℝ
local notation "BD" => CircleProductModel I
local notation "G" => I→Circle

/-- The full real coordinate equivalence uses the genuine native
period-one derivative, with the original primitive torus axes. -/
def actualBookTorusAxisEquiv : Y ≃L[ℝ] BD :=
  (LinearEquiv.ofBijective (actualNativePeriodizationJet (I:=I)).toLinearMap
    actual_native_periodization_jet_bijective).toContinuousLinearEquiv

section Normalize
variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z]

/-- Normalization on the true period-one axes entails normalization
on every original native Lie vector, not merely on chart axes. -/
theorem actual_book_torus_connection_normalization_all :
    letI := standardCircleProductChartedSpace I
    ∀ (φ : SmoothAction BD G F Z) (α : I→Form F Z 1),
    (∀ j i z, Form.eval₁ (α j) z (φ.fundamental (actualBookTorusAxis i) z)=(Pi.single j (1:ℝ) : Y) i) →
    ∀ (j : I) (z : Z) (X : BD),
      Form.eval₁ (α j) z (φ.fundamental X z)=actualBookTorusAxisEquiv.symm X j := by
  letI := standardCircleProductChartedSpace I
  intro φ α hN j z X
  let J : Y≃L[ℝ]BD := actualBookTorusAxisEquiv
  obtain ⟨x,rfl⟩ := J.surjective X
  let O : BD→L[ℝ]F := mfderiv 𝓘(ℝ,BD) 𝓘(ℝ,F) (fun g : G => φ.action g z) 1
  let A : F→L[ℝ]ℝ := nativeOneCovector (α j z)
  let R : Y→L[ℝ]ℝ := A.comp (O.comp J.toContinuousLinearMap)
  have hAE (u : F) : A u=Form.eval₁ (α j) z u := nativeOneCovector_eval (E:=F) (α j z) u
  have hA (i : I) : R (Pi.single i (1:ℝ))=(Pi.single j (1:ℝ) : Y) i := by
    let v : F := φ.fundamental (actualBookTorusAxis i) z
    change A v=_
    exact (hAE v).trans (hN j i z)
  change Form.eval₁ (α j) z (O (J x))=J.symm (J x) j
  rw [J.symm_apply_apply]
  have he : Form.eval₁ (α j) z (O (J x))=R x := (hAE (O (J x))).symm
  rw [he]
  have hSpan : ∑ i, x i • Pi.single i (1:ℝ)=x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  calc
    R x=R (∑ i, x i • Pi.single i (1:ℝ)) := congrArg R hSpan.symm
    _=∑ i, x i • (Pi.single j (1:ℝ) : Y) i := by rw [map_sum]; simp only [map_smul,hA]
    _=x j := by
      rw [Finset.sum_eq_single j]
      · simp [smul_eq_mul]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
end Normalize

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "TD" => BD→L[ℝ]ℝ
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "K" => ActualNativeRegularLevelModel E Y
local notation "IK" => 𝓘(ℝ,K)
local notation "IKY" => ModelWithCorners.prod IK IY

/-- From the true original proper native torus action construct the
connection and genuine invariant horizontal curvature on its actual
regular level. No freeness or quotient/curvature witness is given. -/
theorem actual_proper_book_torus_connection_and_horizontal_curvature :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction BD G E M) (w : SymplecticForm E M) (μ : M→TD)
      (hμ : IsMomentMap ψ w μ), ψ.IsSymplectic w → IsProperMap μ →
    let f : M→Y := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
    ∀ (a : Y) (ha : a∈actualNativeRegularMomentValueSet (E:=E) f),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=E) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
    ∃ (r : ℝ) (hr : 0<r)
      (e : Diffeomorph IKY IE (Z×actualNativeVectorDomainBall Y r)
        (actualNativeVectorMomentBand f hf.continuous a r) ∞)
      (α : I→Form K Z 1),
      let A := actualNativeVectorDomainBall Y r
      let t₀ : A := ⟨0,Metric.mem_ball_self hr⟩
      let g : Z×A→M := fun p => (e p:M)
      let σ : Form (K×Y) (Z×A) 2 := Form.pullback g w.form
      (∀ z t, f (g (z,t))=a+(t:Y)) ∧
      (∀ z : Z, g (z,t₀)=(z:M)) ∧
      (∀ k z t, g (φ.action k z,t)=ψ.action k (g (z,t))) ∧
      σ.IsSymplectic ∧
      (∀ k : G, Form.pullback (E:=K×Y) (actualConstantClockAction (A:=A) φ k) σ=σ) ∧
      (∀ (p : Z×A) (v : K×Y) (i : I),
        Form.eval₂ σ p (φ.fundamental (actualBookTorusAxis i) p.1,0) v=v.2 i) ∧
      (∀ j z u, Form.eval₁ (α j) z u=Form.eval₂ σ (z,t₀) (u,0) (0,Pi.single j (1:ℝ))) ∧
      (∀ j, (α j).IsSmooth) ∧
      (∀ j z (X : BD), Form.eval₁ (α j) z (φ.fundamental X z)=actualBookTorusAxisEquiv.symm X j) ∧
      (∀ j (k : G) z (u : K),
        let L : K→L[ℝ]K := mfderiv IK IK (φ.action k) z
        Form.eval₁ (α j) (φ.action k z) (L u)=Form.eval₁ (α j) z u) ∧
      (∀ j (k : G), Form.pullback (E:=K) (φ.action k) (Form.exteriorDerivative (α j))=
        Form.exteriorDerivative (α j)) ∧
      ∀ j z (X : BD) (v : K), Form.eval₂ (Form.exteriorDerivative (α j)) z (φ.fundamental X z) v=0 ∧
        Form.eval₂ (Form.exteriorDerivative (α j)) z v (φ.fundamental X z)=0 := by
  letI := standardCircleProductChartedSpace I
  letI : LieGroup 𝓘(ℝ,BD) ∞ G := standardCircleProductLieGroup I
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  let f : M→Y := actualBookTorusDualCoordinates ∘ μ
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
  let Z := ActualNativeRegularLevel f a
  let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=E) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hZ
  letI := actualNativeRegularLevel_isManifold f hf a hZ
  let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
  obtain ⟨r,hr,e,hM,hZero,hEq,hS,hσInv,hHam⟩ :=
    actual_proper_book_torus_band_pulled_hamiltonian ψ w μ hμ hSymp hProper a ha
  let A := actualNativeVectorDomainBall Y r
  let g : Z×A→M := fun p => (e p:M)
  let σ : Form (K×Y) (Z×A) 2 := Form.pullback g w.form
  let t₀ : A := ⟨0,Metric.mem_ball_self hr⟩
  obtain ⟨α,hMix,hSm,hNorm,hαInv⟩ :=
    actual_native_vector_band_connection_from_hamiltonian σ hS.1 φ hσInv actualBookTorusAxis hHam t₀
  have hAll := actual_book_torus_connection_normalization_all φ α hNorm
  refine ⟨r,hr,e,α,hM,hZero,hEq,hS,hσInv,hHam,hMix,hSm,hAll,hαInv,fun j k => ?_,?_⟩
  · exact actual_normalized_group_curvature_invariant φ (α j) (hSm j) (hαInv j) k
  · intro j z X v
    let L : BD→L[ℝ]ℝ := (ContinuousLinearMap.proj j).comp actualBookTorusAxisEquiv.symm.toContinuousLinearMap
    have hl : Form.eval₂ (Form.exteriorDerivative (α j)) z (φ.fundamental X z) v=0 :=
      actual_normalized_group_curvature_annihilates_fundamental φ (α j) (hSm j) L (hAll j) (hαInv j) z X v
    refine ⟨hl,?_⟩
    let Ω : K [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative (α j) z
    let U : K := φ.fundamental X z
    have hswap := nativePairContraction_swap Ω v U
    rw [nativePairContraction_eval,nativePairContraction_eval] at hswap
    change Ω ![v,U]=0
    rw [hswap]
    exact neg_eq_zero.mpr hl

#print axioms actual_book_torus_connection_normalization_all
#print axioms actual_proper_book_torus_connection_and_horizontal_curvature
end CannasHarness.Smooth.Ch30BookCircle
