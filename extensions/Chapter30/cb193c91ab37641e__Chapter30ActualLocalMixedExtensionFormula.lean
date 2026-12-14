import CannasHarness.Chapter30ActualMarkedEmbeddingChartSplit

/-! The locally constructed mixed comparison out of two actual
left splits. The target right split is B⁻¹ Q₁*, not a supplied
parameter-dependent choice. Both affine identities and local
smoothness are proved for this exact formula. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W E F : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transport the source pairing on the actual complementary
part to a target covector using both genuine dual precompositions. -/
def actualLocalCrossRhs
    (A : E→L[ℝ](E→L[ℝ]ℝ)) (J₀ : W→L[ℝ]E) (Q₀ : E→L[ℝ]W) (Q₁ : F→L[ℝ]W) :
    E→L[ℝ](F→L[ℝ]ℝ) :=
  ((actualMarkedCoordinateDual Q₁).comp (actualMarkedCoordinateDual J₀)).comp
    (A.comp (ContinuousLinearMap.id ℝ E - J₀.comp Q₀))

/-- Extend the mark, then correct the residual mixed pairing by
the original nondegenerate target form. -/
def actualLocalCrossSolution
    (A : E→L[ℝ](E→L[ℝ]ℝ)) (B : F→L[ℝ](F→L[ℝ]ℝ))
    (J₀ : W→L[ℝ]E) (J₁ : W→L[ℝ]F) (Q₀ : E→L[ℝ]W) (Q₁ : F→L[ℝ]W) : E→L[ℝ]F :=
  J₁.comp Q₀ + B.inverse.comp (actualLocalCrossRhs A J₀ Q₀ Q₁)

theorem actual_localCrossRhs_apply
    (A : E→L[ℝ](E→L[ℝ]ℝ)) (J₀ : W→L[ℝ]E) (Q₀ : E→L[ℝ]W) (Q₁ : F→L[ℝ]W)
    (v : E) (w : F) :
    actualLocalCrossRhs A J₀ Q₀ Q₁ v w = A (v - J₀ (Q₀ v)) (J₀ (Q₁ w)) := rfl

/-- Literal left-split equations imply both required linear/mixed
constraints on the exact constructed comparison. -/
theorem actual_localCrossSolution_spec
    (A : E→L[ℝ](E→L[ℝ]ℝ)) (B : F→L[ℝ](F→L[ℝ]ℝ))
    (J₀ : W→L[ℝ]E) (J₁ : W→L[ℝ]F) (Q₀ : E→L[ℝ]W) (Q₁ : F→L[ℝ]W)
    (h₀ : ∀ u, Q₀ (J₀ u) = u) (h₁ : ∀ u, Q₁ (J₁ u) = u) (hB : B.IsInvertible)
    (hCommon : ∀ u w : W, B (J₁ u) (J₁ w) = A (J₀ u) (J₀ w)) :
    let L := actualLocalCrossSolution A B J₀ J₁ Q₀ Q₁
    (∀ w : W, L (J₀ w) = J₁ w) ∧ ∀ v w, B (L v) (J₁ w) = A v (J₀ w) := by
  let T := actualLocalCrossRhs A J₀ Q₀ Q₁
  have hBack (v : E) : B (B.inverse (T v)) = T v :=
    (hB.inverse_apply_eq.mp (rfl : B.inverse (T v) = B.inverse (T v))).symm
  constructor
  · intro w
    have hT : T (J₀ w) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      change actualLocalCrossRhs A J₀ Q₀ Q₁ (J₀ w) u = 0
      rw [actual_localCrossRhs_apply,h₀,sub_self,map_zero,zero_apply]
    change J₁ (Q₀ (J₀ w)) + B.inverse (T (J₀ w)) = J₁ w
    rw [h₀,hT,map_zero,add_zero]
  · intro v w
    change B (J₁ (Q₀ v) + B.inverse (T v)) (J₁ w) = A v (J₀ w)
    rw [map_add,add_apply,hCommon,hBack]
    change A (J₀ (Q₀ v)) (J₀ w) + actualLocalCrossRhs A J₀ Q₀ Q₁ v (J₁ w) = _
    rw [actual_localCrossRhs_apply,h₁,map_sub,sub_apply]
    ring

variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace Z] [ChartedSpace P Z]
local notation "IZ" => 𝓘(ℝ,P)

/-- Smoothness of the constructed operator, on the true
neighborhood on which the target flat is proven invertible. -/
theorem actual_localCrossSolution_contMDiffOn [CompleteSpace F]
    (A : Z→E→L[ℝ](E→L[ℝ]ℝ)) (B : Z→F→L[ℝ](F→L[ℝ]ℝ))
    (J₀ : Z→W→L[ℝ]E) (J₁ : Z→W→L[ℝ]F) (Q₀ : Z→E→L[ℝ]W) (Q₁ : Z→F→L[ℝ]W)
    (U : Set Z)
    (hA : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ](E→L[ℝ]ℝ)) ∞ A U)
    (hB : ContMDiffOn IZ 𝓘(ℝ,F→L[ℝ](F→L[ℝ]ℝ)) ∞ B U)
    (hI : ∀ z ∈ U, (B z).IsInvertible)
    (hJ₀ : ContMDiffOn IZ 𝓘(ℝ,W→L[ℝ]E) ∞ J₀ U) (hJ₁ : ContMDiffOn IZ 𝓘(ℝ,W→L[ℝ]F) ∞ J₁ U)
    (hQ₀ : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]W) ∞ Q₀ U) (hQ₁ : ContMDiffOn IZ 𝓘(ℝ,F→L[ℝ]W) ∞ Q₁ U) :
    ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]F) ∞
      (fun z ↦ actualLocalCrossSolution (A z) (B z) (J₀ z) (J₁ z) (Q₀ z) (Q₁ z)) U := by
  have hId : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ]E) ∞ (fun _ : Z ↦ ContinuousLinearMap.id ℝ E) U := contMDiffOn_const
  have hD₀ : ContMDiffOn IZ 𝓘(ℝ,(E→L[ℝ]ℝ)→L[ℝ](W→L[ℝ]ℝ)) ∞
      (fun z ↦ actualMarkedCoordinateDual (J₀ z)) U := hJ₀.clm_precomp
  have hD₁ : ContMDiffOn IZ 𝓘(ℝ,(W→L[ℝ]ℝ)→L[ℝ](F→L[ℝ]ℝ)) ∞
      (fun z ↦ actualMarkedCoordinateDual (Q₁ z)) U := hQ₁.clm_precomp
  have hT : ContMDiffOn IZ 𝓘(ℝ,E→L[ℝ](F→L[ℝ]ℝ)) ∞
      (fun z ↦ actualLocalCrossRhs (A z) (J₀ z) (Q₀ z) (Q₁ z)) U :=
    (hD₁.clm_comp hD₀).clm_comp (hA.clm_comp (hId.sub (hJ₀.clm_comp hQ₀)))
  exact (hJ₁.clm_comp hQ₀).add ((actual_contMDiffOn_clmInverse hB hI).clm_comp hT)

#print axioms actual_localCrossRhs_apply
#print axioms actual_localCrossSolution_spec
#print axioms actual_localCrossSolution_contMDiffOn
end CannasHarness.Smooth.Ch30ActualMarkedBundles
