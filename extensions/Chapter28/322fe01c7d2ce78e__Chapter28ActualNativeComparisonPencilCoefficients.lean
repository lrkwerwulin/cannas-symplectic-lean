import CannasHarness.Chapter28ActualLocalNativeComparisonClosed
import CannasHarness.Chapter07TwoFormNondegenerateOpen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Chapter28ActualLocalNativeComparisonSmooth

section Linear
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A true fixed finite real equivalence needed for the open
radical-zero locus; no hypothesis of any nondegenerate pencil input.
It uses the actual finite-dimensional basis and actual continuous
one-slot alternating covector space. -/
def actualFiniteSpaceOneFormDualEquiv :
    E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ) := by
  let B := Module.finBasis ℝ E
  let e₀ : E≃ₗ[ℝ](E→ₗ[ℝ]ℝ) := B.equivFun.trans (B.constr ℝ)
  let e₁ : (E→ₗ[ℝ]ℝ)≃ₗ[ℝ](E→L[ℝ]ℝ) := LinearMap.toContinuousLinearMap
  let e₂ : (E→L[ℝ]ℝ)≃ₗ[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)).toLinearEquiv
  exact (e₀.trans (e₁.trans e₂)).toContinuousLinearEquiv

theorem actualNativeCoefficientRadicalZero_isOpen :
    IsOpen {A:E [⋀^Fin 2]→L[ℝ]ℝ|radicalZero A} :=
  radicalZero_isOpen actualFiniteSpaceOneFormDualEquiv
end Linear

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)

/-- The actual native comparison affine pencil on the unchanged
source. Time zero is the original form; time one is the genuine
native comparison pullback. -/
def actualNativeComparisonAffinePencil
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2) (t:ℝ) : Form E M 2 :=
  A+t•(Form.pullback (C:M→N) B-A)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem actualNativeComparisonAffinePencil_endpoints
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2) :
    actualNativeComparisonAffinePencil C A B 0=A ∧
      actualNativeComparisonAffinePencil C A B 1=Form.pullback (C:M→N) B := by
  constructor
  · simp [actualNativeComparisonAffinePencil]
  · simp only [actualNativeComparisonAffinePencil,one_smul]
    abel

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem actualNativeComparisonAffinePencil_inChart
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2) (p:M) (t:ℝ) (y:E) :
    Form.inChart (actualNativeComparisonAffinePencil C A B t) p y=
      Form.inChart A p y+t•Form.inChart (Form.pullback (C:M→N) B-A) p y := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable [FiniteDimensional ℝ E]

/-- Actual joint time/space C∞ coefficients on the precise open
native comparison chart domain. No global extension of C. -/
theorem actualNativeComparisonAffinePencil_jointSmooth
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M 2) (B:Form F N 2)
    (hA:A.IsSmooth) (hB:B.IsSmooth) (p:M) :
    ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart (actualNativeComparisonAffinePencil C A B z.1) p z.2)
      ((univ:Set ℝ)×ˢ(actualNativeCoefficientDomain (E:=E) C.source p)) := by
  let U : Set (ℝ×E) := (univ:Set ℝ)×ˢ(actualNativeCoefficientDomain (E:=E) C.source p)
  let Δ : Form E M 2 := Form.pullback (C:M→N) B-A
  have h₀ : ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart A p z.2) U :=
    (hA p).comp contDiff_snd.contDiffOn (fun z hz↦hz.2.1)
  have hΔ : ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart Δ p z.2) U :=
    (actualNativeComparisonDifference_coefficients_smooth C A B hA hB p).comp
      contDiff_snd.contDiffOn (fun z hz↦hz.2)
  have hS : ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart A p z.2+z.1•Form.inChart Δ p z.2) U :=
    h₀.add (contDiff_fst.contDiffOn.smul hΔ)
  exact hS.congr (fun z _↦actualNativeComparisonAffinePencil_inChart C A B p z.1 z.2)

end CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
