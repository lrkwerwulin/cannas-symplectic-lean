import CannasHarness.Chapter30ActualProperRegularMomentBand
import CannasHarness.Chapter30ActualBookTorusIsotropicNormal
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawProperMomentBand

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "IV" => 𝓘(ℝ,V)
local notation "IW" => 𝓘(ℝ,W)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold IV ∞ M]

theorem raw_actual_proper_rank_two_buffered_regular_band
    (f : M→W) (hf : ContMDiff IV IW ∞ f) (hp : IsProperMap f) (a : W)
    (ha : ∀ p : M, f p=a → Surjective (mfderiv IV IW f p)) :
    ∃ r : ℝ, 0<r ∧ IsCompact (f ⁻¹' Metric.closedBall a (2*r)) ∧
      IsOpen (f ⁻¹' Metric.ball a r) ∧
      ∀ p : M, f p∈Metric.closedBall a (2*r) → Surjective (mfderiv IV IW f p) := by
  obtain ⟨r,hr,_hu,hc,ho,hd⟩ := actual_native_proper_regular_moment_buffered_band f hf hp a ha
  exact ⟨r,hr,hc,ho,hd⟩

#print axioms raw_actual_proper_rank_two_buffered_regular_band
open Ch27NativeMomentRegularity
open CannasHarness.Chapter29StandardCircleProductManifold
local notation "J" => Fin 2
local notation "Gmod" => CircleProductModel J
local notation "TD" => (Gmod→L[ℝ]ℝ)

/-- Rank-two raw original input. The true normal derivative is literally
the period-one coordinate identity, and the two normal directions
have zero ambient pairing. No right inverse or splitting is supplied. -/
theorem raw_book_rank_two_true_isotropic_moment_normal
    (w : SymplecticForm V M) (μ : M→TD) (p : M) :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction Gmod (J→Circle) V M), IsMomentMap ψ w μ →
      Surjective (mfderiv IV 𝓘(ℝ,TD) μ p) →
      let D : V→L[ℝ]TD := mfderiv IV 𝓘(ℝ,TD) μ p
      ∃ N : (J→ℝ)→L[ℝ]V,
        (∀ (ξ : J→ℝ) (i : J),
          D (N ξ) (actualNativePeriodizationJet (Pi.single i 1))=ξ i) ∧
        (∀ ξ η : J→ℝ, Form.eval₂ w.form p (N ξ) (N η)=0) := by
  letI := standardCircleProductChartedSpace J
  intro ψ hμ hr
  obtain ⟨N,hN,hZero,_hNorm⟩ := actual_original_book_torus_isotropic_moment_normal_at ψ w μ hμ p hr
  exact ⟨N,fun ξ i => congrFun (hN ξ) i,hZero⟩

#print axioms raw_book_rank_two_true_isotropic_moment_normal
end CannasHarness.Smooth.Ch30BookCircle.RawProperMomentBand
