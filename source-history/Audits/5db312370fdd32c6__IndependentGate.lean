import CannasHarness.Chapter30ActualVectorCouplingRelativeDifference
import CannasHarness.Chapter30ActualBookTorusCouplingModel
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawRelative
open CannasHarness.Chapter29StandardCircleProductManifold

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

/-- The genuine original rank-two native input already suffices to
construct the actual signed radial integral and verify that it is
smooth, exact, zero along the full original zero fibre, invariant
and kills every actual coordinate generator. -/
theorem raw_book_rank_two_actual_horizontal_relative_integral :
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
    let P := actualNativeFlatVectorRelativePrimitive (Ω-σ)
    P.IsSmooth ∧ Form.exteriorDerivative P=Ω-σ ∧ (∀ z : Z,P (z,t₀)=0) ∧
      (∀ (p : Z×A) (i : J), Form.eval₁ P p (φ.fundamental (actualBookTorusAxis i) p.1,0)=0) ∧
      ∀ k : G, Form.pullback (E:=K×Y) (actualConstantClockAction (A:=A) φ k) P=P := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  let f : M→Y := actualBookTorusDualCoordinates ∘ μ
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
  let Z := ActualNativeRegularLevel f a
  let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hZ
  letI := actualNativeRegularLevel_isManifold f hf a hZ
  let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
  obtain ⟨r,hr,e,α,_hM,_h0,_hEq,hS,hΩS,hΩC,_hαS,hσI,hΩI,hHam,hSame,_hWin⟩ :=
    actual_proper_book_torus_signed_coupling_and_uniform_pencil ψ w μ hμ hSymp hProper a ha
  exact ⟨r,hr,e,α,actual_vector_coupling_horizontal_relative_difference φ _ _ hS.1 hS.2.1
    hΩS hΩC hσI hΩI ⟨0,Metric.mem_ball_self hr⟩ rfl actualBookTorusAxis hHam hSame⟩

#print axioms raw_book_rank_two_actual_horizontal_relative_integral
end CannasHarness.Smooth.Ch30BookCircle.RawRelative
