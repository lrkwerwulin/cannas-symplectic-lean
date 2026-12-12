import CannasHarness.Chapter30ActualBookTorusBandHamiltonian
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawBandHamiltonian
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => Fin 2
local notation "Y" => (J→ℝ)
local notation "D" => CircleProductModel J
local notation "G" => (J→Circle)
local notation "B" => (D→L[ℝ]ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "K" => ActualNativeRegularLevelModel V Y
local notation "IKY" => ModelWithCorners.prod 𝓘(ℝ,K) IY
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- Independent original rank-two check of actual native geometry and
signed contraction. The off-diagonal mixed value vanishes, and the
diagonal value is +1 in the literal period-one original coordinates. -/
theorem raw_book_rank_two_original_band_signed_pulled_form :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction D G V M)
      (w : SymplecticForm V M) (μ : M→B) (hμ : IsMomentMap ψ w μ),
    ψ.IsSymplectic w → IsProperMap μ →
    let f : M→Y := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
    ∀ (a : Y) (ha : ∀ p : M, f p=a → Surjective (mfderiv IV IY f p)),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
    ∃ (r : ℝ), 0<r ∧
    ∃ e : Diffeomorph IKY IV (Z×actualNativeVectorDomainBall Y r)
      (actualNativeVectorMomentBand f hf.continuous a r) ∞,
      let A := actualNativeVectorDomainBall Y r
      let σ : Form (K×Y) (Z×A) 2 := Form.pullback (E:=K×Y) (fun p : Z×A => (e p:M)) w.form
      σ.IsSymplectic ∧
      (∀ k : G, Form.pullback (E:=K×Y) (actualConstantClockAction (A:=A) φ k) σ=σ) ∧
      ∀ p : Z×A,
        Form.eval₂ σ p (φ.fundamental (actualBookTorusAxis (0:J)) p.1,0)
          (0,Pi.single (1:J) (1:ℝ))=0 ∧
        Form.eval₂ σ p (φ.fundamental (actualBookTorusAxis (1:J)) p.1,0)
          (0,Pi.single (1:J) (1:ℝ))=1 := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  obtain ⟨r,hr,e,_hm,_hzero,_heq,hS,hCov,hHam⟩ :=
    actual_proper_book_torus_band_pulled_hamiltonian ψ w μ hμ hSymp hProper a ha
  refine ⟨r,hr,e,hS,hCov,fun p => ⟨?_,?_⟩⟩
  · have h : (Pi.single (1:J) (1:ℝ) : Y) (0:J)=0 := Pi.single_eq_of_ne (by decide : (0:J)≠1) _
    exact (hHam p (0,Pi.single (1:J) (1:ℝ)) 0).trans h
  · have h : (Pi.single (1:J) (1:ℝ) : Y) (1:J)=1 := Pi.single_eq_same _ _
    exact (hHam p (0,Pi.single (1:J) (1:ℝ)) 1).trans h

#print axioms raw_book_rank_two_original_band_signed_pulled_form
end CannasHarness.Smooth.Ch30BookCircle.RawBandHamiltonian
