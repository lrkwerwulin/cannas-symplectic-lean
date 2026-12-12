import CannasHarness.Chapter30ActualBookTorusCouplingModel
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawNativeCoupling
open CannasHarness.Chapter29StandardCircleProductManifold
open Ch30ActualCircleCoupling

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => Fin 2
local notation "Y" => (J→ℝ)
local notation "BD" => CircleProductModel J
local notation "G" => (J→Circle)
local notation "TD" => (BD→L[ℝ]ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "K" => ActualNativeRegularLevelModel V Y
local notation "IKY" => ModelWithCorners.prod 𝓘(ℝ,K) IY
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- Starting from only original native data, verify the actual
signed model, literal original level form, and common closed
time buffer; there is no assumed connection or model or pencil. -/
theorem raw_book_rank_two_signed_model_and_buffer :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction BD G V M) (w : SymplecticForm V M) (μ : M→TD) (hμ : IsMomentMap ψ w μ),
      ψ.IsSymplectic w → IsProperMap μ →
    let f : M→Y := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
    ∀ (a : Y) (ha : ∀ p : M, f p=a → Surjective (mfderiv IV IY f p)),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
    ∃ (r : ℝ) (hr : 0<r)
      (e : Diffeomorph IKY IV (Z×actualNativeVectorDomainBall Y r)
        (actualNativeVectorMomentBand f hf.continuous a r) ∞)
      (α : J→Form K Z 1),
      let A := actualNativeVectorDomainBall Y r
      let t₀ : A := ⟨0,Metric.mem_ball_self hr⟩
      let σ : Form (K×Y) (Z×A) 2 := Form.pullback (E:=K×Y) (fun p : Z×A => (e p:M)) w.form
      let β : Form K Z 2 := Form.pullback (E:=K) (Subtype.val : Z→M) w.form
      let Ω := actualNativeVectorCouplingForm (A:=A) β α
      Ω.IsClosed ∧
      (∀ k : G, Form.pullback (E:=K×Y) (actualConstantClockAction (A:=A) φ k) Ω=Ω) ∧
      (∀ (p : Z×A) (v : K×Y) (i : J), Form.eval₂ Ω p (φ.fundamental (actualBookTorusAxis i) p.1,0) v=v.2 i) ∧
      (∀ z u (v : K×Y), Form.eval₂ Ω (z,t₀) (u,0) v=Form.eval₂ σ (z,t₀) (u,0) v) ∧
      ∃ δ : ℝ, 0<δ ∧ δ<r ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : Z×A, ‖(p.2:Y)‖<δ →
        actualNativeLeftNondegenerate (show (K×Y) [⋀^Fin 2]→L[ℝ]ℝ from actualNativeCouplingAffine σ Ω s p) := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  obtain ⟨r,hr,e,α,_hM,_hZero,_hEq,_hS,_hΩsm,hΩc,_hαm,_hσI,hΩI,hH,hSame,hWin⟩ :=
    actual_proper_book_torus_signed_coupling_and_uniform_pencil ψ w μ hμ hSymp hProper a ha
  exact ⟨r,hr,e,α,hΩc,hΩI,fun p v i => (hH p v i).2,hSame,hWin⟩

#print axioms raw_book_rank_two_signed_model_and_buffer
end CannasHarness.Smooth.Ch30BookCircle.RawNativeCoupling
