import CannasHarness.Chapter30ActualVectorCouplingEquivariance
import CannasHarness.Chapter30ActualBookTorusBandCurvature

/-! The original proper native torus band has the literal signed
coupling model and a genuine common original continuous pencil
window. This does not yet construct its Moser equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I E M : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "Y" => I→ℝ
local notation "BD" => CircleProductModel I
local notation "G" => I→Circle
local notation "TD" => BD→L[ℝ]ℝ
local notation "IE" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,Y)
local notation "K" => ActualNativeRegularLevelModel E Y
local notation "IK" => 𝓘(ℝ,K)
local notation "IKY" => ModelWithCorners.prod IK IY

/-- In the actual original native regular band, the signed model
is formed using the actual original level inclusion pullback and
the actual constructed invariant normalized connection.
The original and model pencils are genuinely and uniformly
nondegenerate on a positive-width compact-buffered band. -/
theorem actual_proper_book_torus_signed_coupling_and_uniform_pencil :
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
      let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
      let Ω := actualNativeVectorCouplingForm (A:=A) β α
      (∀ z t, f (g (z,t))=a+(t:Y)) ∧
      (∀ z : Z, g (z,t₀)=(z:M)) ∧
      (∀ k z t, g (φ.action k z,t)=ψ.action k (g (z,t))) ∧
      σ.IsSymplectic ∧
      Ω.IsSmooth ∧ Ω.IsClosed ∧
      (∀ i, (α i).IsSmooth) ∧
      (∀ k : G, Form.pullback (E:=K×Y) (actualConstantClockAction (A:=A) φ k) σ=σ) ∧
      (∀ k : G, Form.pullback (E:=K×Y) (actualConstantClockAction (A:=A) φ k) Ω=Ω) ∧
      (∀ (p : Z×A) (v : K×Y) (i : I),
        Form.eval₂ σ p (φ.fundamental (actualBookTorusAxis i) p.1,0) v=v.2 i ∧
        Form.eval₂ Ω p (φ.fundamental (actualBookTorusAxis i) p.1,0) v=v.2 i) ∧
      (∀ z u (v : K×Y), Form.eval₂ Ω (z,t₀) (u,0) v=Form.eval₂ σ (z,t₀) (u,0) v) ∧
      ∃ δ : ℝ, 0<δ ∧ δ<r ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : Z×A, ‖(p.2:Y)‖<δ →
        actualNativeLeftNondegenerate (show (K×Y) [⋀^Fin 2]→L[ℝ]ℝ from actualNativeCouplingAffine σ Ω s p) := by
  letI := standardCircleProductChartedSpace I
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
  have hPF : IsProperMap f := actualBookTorusDualCoordinates.toHomeomorph.isProperMap.comp hProper
  letI : CompactSpace Z := actualNativeRegularLevel_compact_of_originalProper f a hPF
  let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
  obtain ⟨r,hr,e,α,hM,hZero,hEq,hS,hσInv,hHam,hMix,hSm,hNorm,hαInv,_hCurvI,hCurv⟩ :=
    actual_proper_book_torus_connection_and_horizontal_curvature ψ w μ hμ hSymp hProper a ha
  let A := actualNativeVectorDomainBall Y r
  let t₀ : A := ⟨0,Metric.mem_ball_self hr⟩
  let g : Z×A→M := fun p => (e p:M)
  let σ : Form (K×Y) (Z×A) 2 := Form.pullback g w.form
  let β := actualNativeVectorZeroLevelForm σ t₀
  let Ω := actualNativeVectorCouplingForm (A:=A) β α
  have hg : ContMDiff IKY IE ∞ g := contMDiff_subtype_val.comp e.contMDiff
  have hβOrig : β=Form.pullback (E:=K) (Subtype.val : Z→M) w.form :=
    actual_native_vector_zero_form_is_original_pullback g hg w.form t₀ _ hZero
  have hβ := actual_native_vector_zero_level_form_smooth_closed σ hS.1 hS.2.1 t₀
  have hΩ := actual_native_vector_coupling_form_smooth_closed (A:=A) β hβ.1 hβ.2 α hSm
  let X : I→Z→K := fun i z => φ.fundamental (actualBookTorusAxis i) z
  have hN (j i : I) (z : Z) : Form.eval₁ (α j) z (X i z)=(Pi.single j (1:ℝ) : Y) i := by
    change Form.eval₁ (α j) z (φ.fundamental (actualBookTorusAxis i) z)=_
    rw [hNorm]
    have hAxis : actualBookTorusAxisEquiv (Pi.single i (1:ℝ))=actualBookTorusAxis i := rfl
    rw [←hAxis,ContinuousLinearEquiv.symm_apply_apply]
    by_cases h : i=j
    · subst j
      rfl
    · have hj : j≠i := fun e => h e.symm
      rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne h]
  have hC (j i : I) (z : Z) (v : K) : Form.eval₂ (Form.exteriorDerivative (α j)) z (X i z) v=0 :=
    (hCurv j z (actualBookTorusAxis i) v).1
  have hND (s : ℝ) (_hs : s∈Icc (-1:ℝ) 2) (z : Z) :
      actualNativeLeftNondegenerate (show (K×Y) [⋀^Fin 2]→L[ℝ]ℝ from actualNativeCouplingAffine σ Ω s (z,t₀)) :=
    actual_native_vector_coupling_zero_pencil σ hS.2.2 t₀ rfl X hHam α hSm hMix z s
  have hWin := actual_native_vector_affine_pencil_uniform_zero_ball r hr σ Ω hS.1 hΩ.1 hND
  have hCov (k : G) : Form.pullback (E:=K×Y) (actualConstantClockAction (A:=A) φ k) Ω=Ω :=
    actual_native_vector_coupling_model_invariant φ σ t₀ hσInv α hSm hαInv k
  have hΩHam (p : Z×A) (v : K×Y) (i : I) :
      Form.eval₂ Ω p (X i p.1,0) v=v.2 i :=
    actual_native_vector_coupling_hamiltonian σ t₀ X hHam α hSm hN hC p v i
  have hSame (z : Z) (u : K) (v : K×Y) : Form.eval₂ Ω (z,t₀) (u,0) v=Form.eval₂ σ (z,t₀) (u,0) v :=
    actual_native_vector_coupling_matches_tangent_zero σ t₀ rfl α hSm hMix z u v
  have hΩOrig : Ω=actualNativeVectorCouplingForm (A:=A) (Form.pullback (E:=K) (Subtype.val : Z→M) w.form) α :=
    congrArg (fun β₀ => actualNativeVectorCouplingForm (A:=A) β₀ α) hβOrig
  refine ⟨r,hr,e,α,hM,hZero,hEq,hS,?_⟩
  change (actualNativeVectorCouplingForm (A:=A) (Form.pullback (E:=K) (Subtype.val : Z→M) w.form) α).IsSmooth ∧ _
  rw [←hΩOrig]
  exact ⟨hΩ.1,hΩ.2,hSm,hσInv,hCov,fun p v i => ⟨hHam p v i,hΩHam p v i⟩,hSame,hWin⟩

#print axioms actual_proper_book_torus_signed_coupling_and_uniform_pencil
end CannasHarness.Smooth.Ch30BookCircle
