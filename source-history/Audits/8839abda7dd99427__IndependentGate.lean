import CannasHarness.Chapter30ActualVectorZeroMixedPencil
import CannasHarness.Chapter30ActualBookTorusBandHamiltonian

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawBandConnection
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
local notation "IK" => 𝓘(ℝ,K)
local notation "IKY" => ModelWithCorners.prod IK IY
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- Actual invariant normalized connections on the genuine native
proper regular level, from the mixed coefficients of the same true
original band and not assumed as input. -/
theorem raw_book_rank_two_actual_normalized_connection :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction BD G V M) (w : SymplecticForm V M) (μ : M→TD)
      (hμ : IsMomentMap ψ w μ), ψ.IsSymplectic w → IsProperMap μ →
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
      (∀ j z u, Form.eval₁ (α j) z u=Form.eval₂ σ (z,t₀) (u,0) (0,Pi.single j (1:ℝ))) ∧
      (∀ j, (α j).IsSmooth) ∧
      (∀ j i (z : Z), Form.eval₁ (α j) z (φ.fundamental (actualBookTorusAxis i) z)=(Pi.single j (1:ℝ) : Y) i) ∧
      (∀ j (g : G) z (u : K),
        let L : K→L[ℝ]K := mfderiv IK IK (φ.action g) z
        Form.eval₁ (α j) (φ.action g z) (L u)=Form.eval₁ (α j) z u) := by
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
  obtain ⟨r,hr,e,_hm,_hzero,_heq,hS,hCov,hHam⟩ :=
    actual_proper_book_torus_band_pulled_hamiltonian ψ w μ hμ hSymp hProper a ha
  let A := actualNativeVectorDomainBall Y r
  let σ : Form (K×Y) (Z×A) 2 := Form.pullback (E:=K×Y) (fun p : Z×A => (e p:M)) w.form
  obtain ⟨α,hMix,hSm,hNorm,hCovα⟩ :=
    actual_native_vector_band_connection_from_hamiltonian σ hS.1 φ hCov actualBookTorusAxis hHam
      (⟨0,Metric.mem_ball_self hr⟩ : A)
  exact ⟨r,hr,e,α,hMix,hSm,hNorm,hCovα⟩

/-- At zero, a purely normal perturbation of the actual type of
two-form need not vanish for the whole line to be nondegenerate. -/
theorem raw_rank_two_pure_normal_pencil
    (S Q : (V×Y) [⋀^Fin 2]→L[ℝ]ℝ) (X : J→V)
    (hS : ∀ u : V×Y, (∀ v : V×Y,S ![u,v]=0) → u=0)
    (hHam : ∀ i (v : V×Y), S ![(X i,0),v]=v.2 i)
    (hSame : ∀ (u : V) (v : V×Y), Q ![(u,0),v]=S ![(u,0),v])
    (s : ℝ) (w : V×Y) (hw : ∀ v : V×Y, ((1-s)•S+s•Q) ![w,v]=0) : w=0 :=
  actual_vector_zero_mixed_pencil_left_nondegenerate S Q X hS hHam hSame s w hw

#print axioms raw_book_rank_two_actual_normalized_connection
#print axioms raw_rank_two_pure_normal_pencil
end CannasHarness.Smooth.Ch30BookCircle.RawBandConnection
