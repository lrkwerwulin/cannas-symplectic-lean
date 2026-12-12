import CannasHarness.Chapter30ActualNativeRegularBandDiffeomorph
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawNativeBand
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => Fin 2
local notation "U" => (J→ℝ)
local notation "VD" => CircleProductModel J
local notation "IV" => 𝓘(ℝ,V)
local notation "IU" => 𝓘(ℝ,U)
local notation "K" => ActualNativeRegularLevelModel V U
local notation "IKU" => ModelWithCorners.prod 𝓘(ℝ,K) IU
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- Genuine rank-two native compact regular band: moment equation,
literal open subsets, inverse second coordinate, zero inclusion and
equivariance, with no supplied chart, flow, free action or quotient. -/
theorem raw_standard_rank_two_native_whole_band :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction VD (J→Circle) V M) (μ : M→U)
      (hμ : ContMDiff IV IU ∞ μ),
      IsProperMap μ →
      ∀ (hInv : ∀ g p, μ (ψ.action g p)=μ p)
        (a : U) (hReg : ∀ p : M, μ p=a → Surjective (mfderiv IV IU μ p)),
      let Z := ActualNativeRegularLevel μ a
      let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) μ z) :=
        fun z => hReg z.1 z.2
      letI := actualNativeRegularLevelChartedSpace μ hμ a hZ
      ∃ (r : ℝ) (hr : 0<r)
        (e : Diffeomorph IKU IV (Z × actualNativeVectorDomainBall U r)
          (actualNativeVectorMomentBand μ hμ.continuous a r) ∞),
        (∀ z t, μ (e (z,t):M)=a+(t:U)) ∧
        (∀ p, ((e.symm p).2:U)=μ (p:M)-a) ∧
        (∀ z, (e (z,⟨0,Metric.mem_ball_self hr⟩):M)=(z:M)) ∧
        (∀ k (z : Z) t, (e (⟨ψ.action k (z:M),(hInv k z).trans z.2⟩,t):M)=
          ψ.action k (e (z,t):M)) := by
  letI := standardCircleProductChartedSpace J
  letI : LieGroup 𝓘(ℝ,VD) ∞ (J→Circle) := standardCircleProductLieGroup J
  letI : MeasurableSpace (J→Circle) := borel _
  letI : BorelSpace (J→Circle) := ⟨rfl⟩
  intro ψ μ hμ hProper hInv a hReg
  exact actual_proper_equivariant_native_regular_moment_band_diffeomorph ψ μ hμ hProper hInv a hReg

#print axioms raw_standard_rank_two_native_whole_band
end CannasHarness.Smooth.Ch30BookCircle.RawNativeBand
