import CannasHarness.Chapter30ActualMarkedHaarAverage
import Mathlib.MeasureTheory.Group.Integral

/-! The genuine averaged map is linear in each actual fibre and
covariant under the whole original group, not merely the stabilizer.
Use the moving-base native derivative law and right invariance of
the actual compact probability Haar. No initial family is constructed. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section
open Set Function Bundle Topology MeasureTheory Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {D G W Z E M F N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IG" => 𝓘(ℝ,D)
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- The original spatial action jet at the original moving mark. -/
def actualMarkedSpatialActionJet (b : SmoothAction D G E M) (i : C^∞⟮IZ,Z;IM,M⟯)
    (g : G) (z : Z) : E→L[ℝ]E :=
  mfderiv IM IM (b.action g) (i z)

/-- The actual native derivative multiplication law at a moving
base point. The true base equality is original equivariance. -/
theorem actual_markedSpatialActionJet_mul
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (he : ∀ g z, i (a.action g z) = b.action g (i z))
    (g k : G) (z : Z) (v : E) :
    actualMarkedSpatialActionJet b i (g*k) z v =
      actualMarkedSpatialActionJet b i g (a.action k z) (actualMarkedSpatialActionJet b i k z v) := by
  have hg : ContMDiff IM IM ∞ (b.action g) :=
    b.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hk : ContMDiff IM IM ∞ (b.action k) :=
    b.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hEq : b.action (g*k) = b.action g ∘ b.action k := funext (b.mul g k)
  unfold actualMarkedSpatialActionJet
  rw [hEq]
  exact mfderiv_comp_apply_of_eq (f:=b.action k) (g:=b.action g) (x:=i z) (y:=i (a.action k z))
    (hg.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp)) (he k z).symm v

/-- Pointwise change of group parameter for the genuine integrand,
with the full original transported source vector. This is not the
stabilizer-only identity. -/
theorem actual_markedHaarIntegrandValue_covariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (g k : G) (z : Z) (v : E) :
    actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L (a.action k z)
      (actualMarkedSpatialActionJet b₀ i₀ k z v) g =
        actualMarkedSpatialActionJet b₁ i₁ k z (actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v (g*k)) := by
  let d₀ := actualMarkedSpatialActionJet b₀ i₀
  let d₁ := actualMarkedSpatialActionJet b₁ i₁
  change d₁ g⁻¹ (a.action g (a.action k z))
    (L (a.action g (a.action k z)) (d₀ g (a.action k z) (d₀ k z v))) =
      d₁ k z (d₁ (g*k)⁻¹ (a.action (g*k) z) (L (a.action (g*k) z) (d₀ (g*k) z v)))
  have hbase : a.action g (a.action k z) = a.action (g*k) z := (a.mul g k z).symm
  have hvec : d₀ g (a.action k z) (d₀ k z v) = d₀ (g*k) z v :=
    (actual_markedSpatialActionJet_mul a b₀ i₀ he₀ g k z v).symm
  rw [hvec,hbase]
  let y := a.action (g*k) z
  let w := L y (d₀ (g*k) z v)
  have hReturn : a.action (g*k)⁻¹ y = z := by
    change a.action (g*k)⁻¹ (a.action (g*k) z) = z
    rw [← a.mul,inv_mul_cancel,a.one]
  have hk : k*(g*k)⁻¹ = g⁻¹ := by rw [mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  calc
    d₁ g⁻¹ y w = d₁ (k*(g*k)⁻¹) y w := congrArg (fun h : G ↦ d₁ h y w) hk.symm
    _ = d₁ k (a.action (g*k)⁻¹ y) (d₁ (g*k)⁻¹ y w) :=
      actual_markedSpatialActionJet_mul a b₁ i₁ he₁ k (g*k)⁻¹ y w
    _ = d₁ k z (d₁ (g*k)⁻¹ y w) := by rw [hReturn]

variable [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace F]

section Linear
variable [FiniteDimensional ℝ E]

/-- The same actual vector integral, as a continuous-linear map in
the original fibre. The finite-dimensional source is the book case. -/
def actualMarkedHaarAveragedLinear
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (ν : Measure G) [IsFiniteMeasure ν] (z : Z) : E→L[ℝ]F :=
  LinearMap.toContinuousLinearMap
    { toFun := actualMarkedHaarAverageValue a b₀ b₁ i₀ i₁ L ν z
      map_add' := by
        intro v w
        have hv := actual_markedHaarIntegrandValue_integrable a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν z v
        have hw := actual_markedHaarIntegrandValue_integrable a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν z w
        unfold actualMarkedHaarAverageValue
        rw [← integral_add hv hw]
        exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
          simp only [actualMarkedHaarIntegrandValue,actual_markedHaarBundleIntegrand_fibre,map_add]
      map_smul' := by
        intro r v
        change (∫ g : G, actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z (r • v) g ∂ν) =
          r • ∫ g : G, actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g ∂ν
        rw [← integral_smul]
        exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
          simp only [actualMarkedHaarIntegrandValue,actual_markedHaarBundleIntegrand_fibre,
            ContinuousLinearMap.map_smul_of_tower] }

end Linear

variable [T2Space G] [IsTopologicalGroup G]

/-- The actual Haar-averaged linear comparison is covariant over
the whole original common manifold, as an identity on every
original input tangent vector at each point. -/
theorem actual_markedUnitHaarAverage_covariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (k : G) (z : Z) (v : E) :
    actualMarkedHaarAverageValue a b₀ b₁ i₀ i₁ L (actualMarkedUnitHaar G) (a.action k z)
      (actualMarkedSpatialActionJet b₀ i₀ k z v) =
        actualMarkedSpatialActionJet b₁ i₁ k z
          (actualMarkedHaarAverageValue a b₀ b₁ i₀ i₁ L (actualMarkedUnitHaar G) z v) := by
  let ν := actualMarkedUnitHaar G
  letI : IsProbabilityMeasure ν := ⟨actual_markedUnitHaar_univ⟩
  letI : Measure.IsMulRightInvariant ν := actual_markedUnitHaar_right
  letI : MeasurableMul G :=
    ⟨fun g ↦ (continuous_const_mul g).measurable,fun g ↦ (continuous_mul_const g).measurable⟩
  let f := actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v
  let T := actualMarkedSpatialActionJet b₁ i₁ k z
  have hi := actual_markedHaarIntegrandValue_integrable a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν z v
  calc
    _ = ∫ g : G, T (f (g*k)) ∂ν :=
      integral_congr_ae <| Eventually.of_forall fun g ↦
        actual_markedHaarIntegrandValue_covariance a b₀ b₁ i₀ i₁ L he₀ he₁ g k z v
    _ = ∫ g : G, T (f g) ∂ν := integral_mul_right_eq_self (fun g ↦ T (f g)) k
    _ = _ := T.integral_comp_comm hi

/-- The same covariance in the literal two total spaces; both
base point and native derivative vector are transported. -/
theorem actual_markedUnitHaarAverageTotal_covariance
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (k : G) (t : ActualMarkedTangentBundle i₀) :
    actualMarkedHaarAverageTotal a b₀ b₁ i₀ i₁ L (actualMarkedUnitHaar G)
      (actualMarkedNativeTangentAction a b₀ i₀ (k,t)) =
      actualMarkedNativeTangentAction a b₁ i₁
        (k,actualMarkedHaarAverageTotal a b₀ b₁ i₀ i₁ L (actualMarkedUnitHaar G) t) := by
  rcases t with ⟨z,v⟩
  exact congrArg (fun w : F ↦ (⟨a.action k z,w⟩ : ActualMarkedTangentBundle i₁))
    (actual_markedUnitHaarAverage_covariance a b₀ b₁ i₀ i₁ L he₀ he₁ hL k z v)

#print axioms actual_markedSpatialActionJet_mul
#print axioms actual_markedHaarIntegrandValue_covariance
#print axioms actualMarkedHaarAveragedLinear
#print axioms actual_markedUnitHaarAverage_covariance
#print axioms actual_markedUnitHaarAverageTotal_covariance
end CannasHarness.Smooth.Ch30ActualMarkedBundles
