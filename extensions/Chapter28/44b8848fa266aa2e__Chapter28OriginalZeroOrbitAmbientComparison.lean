import CannasHarness.Chapter28CanonicalSourceZeroComparison

/-! Whole ORIGINAL ambient tensor comparison on the actual quotient's
zero orbit. Surjective native source lifts make the conclusion valid
on EVERY ambient tangent vector, not just orbit tangent directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28ActualBasicFormDescent
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Chapter28CanonicalSourceZeroComparison
open CannasHarness.Chapter28ActualFiberContraction

section OriginalMap
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (T : ActualTopologicalAssociatedTube ψ p C)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,N)
local instance quotientCharts : ChartedSpace E (TubeQuotient T) := tubeChartedSpace T
local instance sourceCharts : ChartedSpace (D×N) (G×normalOpen T) := associatedSourceChartedSpace T

/-- ACTUAL original-manifold tube map, not a supplied comparison map. -/
def originalTubeMap (q : TubeQuotient T) : M := (actualTubeHomeomorph T q).val

/-- Actual native smoothness of that original-manifold map. -/
theorem originalTubeMap_smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (originalTubeMap T) :=
  (contMDiff_subtype_val (U := tubeOpen T)).comp (actualTubeDiffeomorph T).contMDiff_toFun

/-- Literal original source formula. -/
theorem originalTubeMap_projection (z : G×normalOpen T) :
    originalTubeMap T (tubeProjection T z) = actualSaturationMap T z :=
  tubeProjection_identification T z

/-- The TRUE original-manifold derivative on actual projected source
vectors is exactly the original saturation derivative. -/
theorem originalTubeMap_native_projection (z : G×normalOpen T) (u : D×N) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T z) (projectionDifferential T z u) =
      mfderiv IP 𝓘(ℝ,E) (actualSaturationMap T) z u := by
  have h := mfderiv_comp z ((originalTubeMap_smooth T).mdifferentiableAt (by simp))
    ((tubeProjection_smooth T).mdifferentiableAt (by simp))
  have hFun : originalTubeMap T ∘ tubeProjection T = actualSaturationMap T :=
    funext (originalTubeMap_projection T)
  rw [hFun] at h
  exact (congrArg (fun A : (D×N) →L[ℝ] E ↦ A u) h).symm

/-- Actual zero point maps to the original orbit point. -/
theorem originalTubeMap_zero (g : G) :
    originalTubeMap T (tubeProjection T (g,⟨0,T.normal_zero⟩)) = ψ.action g p := by
  rw [originalTubeMap_projection]
  change ψ.action g (C.chart.symm (0 : E)) = ψ.action g p
  rw [C.inverse_center]
end OriginalMap

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (omega : M → LinearMap.BilinForm ℝ E) (S : ActualCanonicalOrbitFiber ψ p (omega p))
  (hn : (omega p).Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Y" => D×N
local instance actualQuotientCharts : ChartedSpace E (TubeQuotient T) := tubeChartedSpace T
local instance actualQuotientManifold : IsManifold 𝓘(ℝ,E) ∞ (TubeQuotient T) := tube_isManifold T
local instance actualSourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T
variable (F : ActualOrbitLocalFactorization ψ p) (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
  (R : UniformOrbitProduct T)

include ha homega R in
/-- WHOLE ambient original-zero-orbit equality. u,v are ARBITRARY
quotient tangent vectors of full original dimension E; source lifts
exist by the proved submersion, not an orbit-tangent restriction. -/
theorem canonicalAssociatedSymplecticForm_zero_original (g : G) (u v : E) :
    (canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R).form
      (tubeProjection T (g,⟨0,T.normal_zero⟩)) ![u,v] =
        omega (ψ.action g p)
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) u)
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) v) := by
  let z : G×normalOpen T := (g,⟨0,T.normal_zero⟩)
  let Q := canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R
  obtain ⟨a,haLift⟩ := tubeProjection_native_surjective T R z u
  obtain ⟨b,hbLift⟩ := tubeProjection_native_surjective T R z v
  have hPull := congrFun (canonicalAssociatedSymplecticForm_pullback S hn C T F omega rfl ha homega R) z
  have hEval := congrArg (fun A : Y [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![a,b]) hPull
  change Q.form (tubeProjection T z) ((projectionDifferential T z) ∘ ![a,b]) =
    canonicalOldCouplingTwoForm S hn C T F z ![a,b] at hEval
  have ht : (projectionDifferential T z) ∘ ![a,b] = ![u,v] := by
    funext i
    fin_cases i
    · exact haLift
    · exact hbLift
  have hSource := canonicalOldCoupling_zero_original omega S hn C T F ha homega g a b
  have hA := originalTubeMap_native_projection T z a
  have hB := originalTubeMap_native_projection T z b
  have hUA : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T z) u =
      mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,E) (actualSaturationMap T) z a :=
    (congrArg (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T z)) haLift).symm.trans hA
  have hVB : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T z) v =
      mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,E) (actualSaturationMap T) z b :=
    (congrArg (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T z)) hbLift).symm.trans hB
  exact ((congrArg (Q.form (tubeProjection T z)) ht).symm.trans hEval).trans
    (hSource.trans (congrArg₂ (fun x y : E ↦ omega (ψ.action g p) x y) hUA.symm hVB.symm))

include ha homega R in
/-- Native FORM equality on the WHOLE ambient fiber of every zero-orbit
point. hEta only identifies the original form with its bilinear tensor
notation; it is not a model matching or zero-orbit equality hypothesis. -/
theorem canonicalAssociatedSymplecticForm_zero_native_pullback
    (eta : Form E M 2)
    (hEta : ∀ (g : G) (u v : E), eta (ψ.action g p) ![u,v] = omega (ψ.action g p) u v)
    (q : TubeQuotient T) (hq : q ∈ zeroOrbit T) :
    (canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R).form q =
      Form.pullback (E := E) (F := E) (originalTubeMap T) eta q := by
  obtain ⟨g,rfl⟩ := hq
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : vs = ![vs 0,vs 1] := by funext i;fin_cases i <;> rfl
  rw [hv]
  have hWhole := canonicalAssociatedSymplecticForm_zero_original omega S hn C T F ha homega R g (vs 0) (vs 1)
  have he := hEta g
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) (vs 0))
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) (vs 1))
  have hPoint := originalTubeMap_zero T g
  have hTuple : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩))) ∘ ![vs 0,vs 1] =
      ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) (vs 0),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩)) (vs 1)] := by
    funext i;fin_cases i <;> rfl
  change _ = eta (originalTubeMap T (tubeProjection T (g,⟨0,T.normal_zero⟩)))
    ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T) (tubeProjection T (g,⟨0,T.normal_zero⟩))) ∘ ![vs 0,vs 1])
  exact hWhole.trans (he.symm.trans ((congrArg (eta (ψ.action g p)) hTuple).symm.trans
    (congrArg (fun x : M ↦ eta x ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (originalTubeMap T)
      (tubeProjection T (g,⟨0,T.normal_zero⟩))) ∘ ![vs 0,vs 1])) hPoint).symm))

end CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
