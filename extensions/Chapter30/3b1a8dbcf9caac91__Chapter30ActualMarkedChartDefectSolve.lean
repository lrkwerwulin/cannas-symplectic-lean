import CannasHarness.Chapter30ActualMarkedLocalLinearCoordinates
import CannasHarness.Chapter30ActualCoisotropicStabilizerFirstJet

/-! The local half-defect solve uses the genuine conjugated
ambient forms and the given smooth map's actual CLM coefficient.
Nondegeneracy proves invertibility of the true flat before the
smooth inversion theorem is applied. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles
open CannasHarness.Smooth.Ch30ActualFixedFibreJet

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- Smooth inversion on the true locus where a continuous-linear
family has bijective members. This requires no separately supplied
smooth family of inverses. -/
theorem actual_contMDiffOn_clmInverse [CompleteSpace E]
    {A : Z→E→L[ℝ]F} {U : Set Z}
    (hA : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]F) ∞ A U) (hi : ∀ z ∈ U, (A z).IsInvertible) :
    ContMDiffOn IZ 𝓘(ℝ,F→L[ℝ]E) ∞ (fun z ↦ (A z).inverse) U := by
  intro z hz
  exact ((hi z hz).contDiffAt_map_inverse (n:=∞)).contMDiffAt.comp_contMDiffWithinAt z (hA z hz)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- In the literal ambient-induced tangent frame, the original flat
is invertible because the original symplectic form is nondegenerate
and the inverse bundle chart is a genuine fibre isomorphism. -/
theorem actual_markedChartFlat_isInvertible
    (om : Form E M 2) (hω : Form.IsNondegenerate om)
    (i : C^∞⟮IZ,Z;IM,M⟯) (p : M) (z : Z) (hz : z ∈ (actualMarkedAmbientFrame i p).baseSet) :
    (actualMarkedChartFlat om i p z).IsInvertible := by
  let e := actualMarkedAmbientFrame i p
  let J : E≃L[ℝ]E := (show E≃L[ℝ]E from e.continuousLinearEquivAt ℝ z hz).symm
  let A₀ := actualNativeFibreBilin om (i z)
  let B : LinearMap.BilinForm ℝ E := A₀.comp J.toLinearEquiv.toLinearMap J.toLinearEquiv.toLinearMap
  have hA := actual_nativeFibreBilin_nondegenerate om hω (i z)
  have hB : B.Nondegenerate := by
    refine ⟨?_,?_⟩
    · intro v hv
      apply J.injective
      rw [map_zero]
      refine hA.1 (J v) (fun u ↦ ?_)
      obtain ⟨w,rfl⟩ := J.surjective u
      exact hv w
    · intro v hv
      apply J.injective
      rw [map_zero]
      refine hA.2 (J v) (fun u ↦ ?_)
      obtain ⟨w,rfl⟩ := J.surjective u
      exact hv w
  let K : E ≃ₗ[ℝ] (E→L[ℝ]ℝ) := (B.toDual hB).trans LinearMap.toContinuousLinearMap
  refine ⟨K.toContinuousLinearEquiv,?_⟩
  ext u v
  change actualNativeFibreBilin om (i z) (J u) (J v) = actualMarkedChartFlat om i p z u v
  exact (actual_nativeFibreBilin_eval om (i z) (J u) (J v)).trans
    ((actual_markedChartFlat_eval om i p z hz u v).symm)

variable [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Precomposition of a true continuous functional, as a CLM in
both the spatial transport operator and the functional. -/
def actualMarkedCoordinateDual :
    (E→L[ℝ]F) →L[ℝ] ((F→L[ℝ]ℝ)→L[ℝ](E→L[ℝ]ℝ)) :=
  (ContinuousLinearMap.compL ℝ E F ℝ).flip

/-- Full actual bilinear defect with the correct A−L*B sign, in
the same two original pullback trivializations. -/
def actualMarkedChartDefect
    (om₀ : Form E M 2) (om₁ : Form F N 2)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (z : Z) : E→L[ℝ](E→L[ℝ]ℝ) :=
  let A := actualMarkedChartFlat om₀ i₀ p₀ z
  let B := actualMarkedChartFlat om₁ i₁ p₁ z
  let X := actualMarkedChartLinear i₀ i₁ L p₀ p₁ z
  A - ((actualMarkedCoordinateDual X).comp (B.comp X))

omit [FiniteDimensional ℝ E] in
theorem actual_markedChartDefect_eval
    (om₀ : Form E M 2) (om₁ : Form F N 2)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (z : Z) (v w : E) :
    actualMarkedChartDefect om₀ om₁ i₀ i₁ L p₀ p₁ z v w =
      actualMarkedChartFlat om₀ i₀ p₀ z v w -
        actualMarkedChartFlat om₁ i₁ p₁ z (actualMarkedChartLinear i₀ i₁ L p₀ p₁ z v)
          (actualMarkedChartLinear i₀ i₁ L p₀ p₁ z w) := rfl

/-- The actual solved local operator for the half defect. -/
def actualMarkedChartHalfDefect
    (om₀ : Form E M 2) (om₁ : Form F N 2)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N) (z : Z) : E→L[ℝ]E :=
  (actualMarkedChartFlat om₀ i₀ p₀ z).inverse.comp
    ((1/2 : ℝ) • actualMarkedChartDefect om₀ om₁ i₀ i₁ L p₀ p₁ z)

variable [IsManifold 𝓘(ℝ,W) ∞ Z]

/-- Smoothness on the exact common chart base. The coefficient and
the inverse are the actual ones, and no smoothness for either is
inserted as an extra premise. -/
theorem actual_markedChartHalfDefect_contMDiffOn
    (om₀ : Form E M 2) (om₁ : Form F N 2)
    (h₀ : Form.IsSmooth om₀) (h₁ : Form.IsSmooth om₁) (hω : Form.IsNondegenerate om₀)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (L : Z→E→L[ℝ]F) (p₀ : M) (p₁ : N)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L)) :
    ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]E) ∞ (actualMarkedChartHalfDefect om₀ om₁ i₀ i₁ L p₀ p₁)
      ((actualMarkedAmbientFrame i₀ p₀).baseSet ∩ (actualMarkedAmbientFrame i₁ p₁).baseSet) := by
  let C := (actualMarkedAmbientFrame i₀ p₀).baseSet ∩ (actualMarkedAmbientFrame i₁ p₁).baseSet
  let A := actualMarkedChartFlat om₀ i₀ p₀
  let B := actualMarkedChartFlat om₁ i₁ p₁
  let X := actualMarkedChartLinear i₀ i₁ L p₀ p₁
  have hA : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ](E→L[ℝ]ℝ)) ∞ A C :=
    (actual_markedChartFlat_contMDiffOn om₀ h₀ i₀ p₀).mono inter_subset_left
  have hB : ContMDiffOn IZ 𝓘(ℝ,F→L[ℝ](F→L[ℝ]ℝ)) ∞ B C :=
    (actual_markedChartFlat_contMDiffOn om₁ h₁ i₁ p₁).mono inter_subset_right
  have hX : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]F) ∞ X C :=
    actual_markedChartLinear_contMDiffOn i₀ i₁ L p₀ p₁ hL
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi : ContMDiffOn IZ 𝓘(ℝ,(E→L[ℝ]ℝ)→L[ℝ]E) ∞ (fun z ↦ (A z).inverse) C :=
    actual_contMDiffOn_clmInverse hA (fun z hz ↦ actual_markedChartFlat_isInvertible om₀ hω i₀ p₀ z hz.1)
  have hDual : ContMDiffOn IZ 𝓘(ℝ,(F→L[ℝ]ℝ)→L[ℝ](E→L[ℝ]ℝ)) ∞
      (fun z ↦ actualMarkedCoordinateDual (X z)) C := hX.clm_precomp
  have hD : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ](E→L[ℝ]ℝ)) ∞
      (actualMarkedChartDefect om₀ om₁ i₀ i₁ L p₀ p₁) C :=
    hA.sub (hDual.clm_comp (hB.clm_comp hX))
  have hHalf : ContMDiffOn IZ 𝓘(ℝ,ℝ) ∞ (fun _ : Z ↦ (1/2:ℝ)) C := contMDiffOn_const
  exact hi.clm_comp (hHalf.smul hD)

#print axioms actual_contMDiffOn_clmInverse
#print axioms actual_markedChartFlat_isInvertible
#print axioms actual_markedChartDefect_eval
#print axioms actual_markedChartHalfDefect_contMDiffOn
end CannasHarness.Smooth.Ch30ActualMarkedBundles
