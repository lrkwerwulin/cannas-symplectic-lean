import CannasHarness.Chapter30ActualEquivariantCommonBandFields
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawCommonTransverse
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => Fin 2
local notation "Vtarget" => (J→ℝ)
local notation "VD" => CircleProductModel J
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => 𝓘(ℝ,Vtarget)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- Two actual coordinate directions share the same true proper support
bump: the formal result has a common band, not two abstract widths. -/
theorem raw_common_true_rank_two_transverse_fields
    (μ : M→Vtarget) (hμ : ContMDiff IV IT ∞ μ) (hp : IsProperMap μ)
    (a : Vtarget) (hReg : ∀ p : M, μ p=a → Surjective (mfderiv IV IT μ p)) :
    ∃ c : ContDiffBump a, ∃ V₀ V₁ : SmoothVectorField V M,
      (∀ p, (mfderiv IV IT μ p) (V₀.atPoint p)=c (μ p) • Pi.single (0:J) 1) ∧
      (∀ p, (mfderiv IV IT μ p) (V₁.atPoint p)=c (μ p) • Pi.single (1:J) 1) ∧
      IsCompact (closure {p | V₀.atPoint p≠0}) ∧ IsCompact (closure {p | V₁.atPoint p≠0}) := by
  obtain ⟨c,hc⟩ := actual_proper_common_band_compact_transverse_fields μ hμ hp a hReg
  obtain ⟨W₀,hd₀,_hS₀,hK₀⟩ := hc (Pi.single (0:J) 1)
  obtain ⟨W₁,hd₁,_hS₁,hK₁⟩ := hc (Pi.single (1:J) 1)
  exact ⟨c,W₀,W₁,hd₀,hd₁,hK₀,hK₁⟩

/-- Literal native rank-two torus with no supplied transverse section
or invariant metric. Both vector fields have genuine equivariance
and use the exact same target bump derivative. -/
theorem raw_standard_torus_two_equivariant_transverse_fields :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction VD (J→Circle) V M)
      (μ : M→Vtarget), ContMDiff IV IT ∞ μ → IsProperMap μ →
      (∀ g p, μ (ψ.action g p)=μ p) →
      ∀ a : Vtarget, (∀ p : M, μ p=a → Surjective (mfderiv IV IT μ p)) →
      let Dμ : M→(V→L[ℝ]Vtarget) := fun p => mfderiv IV IT μ p
      ∃ c : ContDiffBump a,
        ∀ i : J, ∃ Vᵢ : SmoothVectorField V M,
          (∀ g p, Vᵢ.atPoint (ψ.action g p)=
            (mfderiv IV IV (ψ.action g) p) (Vᵢ.atPoint p)) ∧
          (∀ p, Dμ p (Vᵢ.atPoint p)=c (μ p) • (Pi.single i (1:ℝ) : Vtarget)) ∧
          IsCompact (closure {p | Vᵢ.atPoint p≠0}) := by
  letI := standardCircleProductChartedSpace J
  letI : LieGroup 𝓘(ℝ,VD) ∞ (J→Circle) := standardCircleProductLieGroup J
  letI : MeasurableSpace (J→Circle) := borel _
  letI : BorelSpace (J→Circle) := ⟨rfl⟩
  intro ψ μ hμ hProper hInv a hReg
  obtain ⟨c,hc⟩ := actual_proper_common_band_equivariant_transverse_fields ψ μ hμ hProper hInv a hReg
  refine ⟨c,fun i => ?_⟩
  obtain ⟨W,hEqui,hD,_hSupp,hK⟩ := hc (Pi.single i (1:ℝ))
  exact ⟨W,hEqui,hD,hK⟩

#print axioms raw_common_true_rank_two_transverse_fields
#print axioms raw_standard_torus_two_equivariant_transverse_fields
end CannasHarness.Smooth.Ch30BookCircle.RawCommonTransverse
