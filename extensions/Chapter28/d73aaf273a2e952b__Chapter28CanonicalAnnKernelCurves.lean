import CannasHarness.Chapter28CanonicalAnnProductQuotient
import CannasHarness.Chapter28OpenProductInclusion
import CannasHarness.Chapter28ActualBalancedKernelRange

/-! Actual full-H curves in the genuine smaller ann-product source.
Native smoothness/jets and zero projection derivative are derived from
the original geometry; no stabilizer Lie atlas or kernel matching supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalAnnKernelCurves
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Chapter28ActualBalancedKernelRange
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28OpenProductInclusion
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAnnProductQuotient
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (F : ActualOrbitLocalFactorization ψ p)
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,Fiber)
local instance ambientCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)

/-- Actual smaller-source native projection differential. -/
def annProjectionDifferential (z : G×annProductOpen S hn C T) : X →L[ℝ] E := by
  letI := tubeChartedSpace T
  exact mfderiv IP 𝓘(ℝ,E) (annProductProjection S hn C T) z

/-- Actual H curve lifted into the true invariant smaller ann source. -/
def annKernelCurve (b : K) (z : G×annProductOpen S hn C T) (t : ℝ) : G×annProductOpen S hn C T :=
  annBalancedMap S hn C T (actualKernelStabilizerCurve F b t) z

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Literal inclusion equality with the already derived original native curve. -/
theorem annKernelCurve_inclusion (b : K) (z : G×annProductOpen S hn C T) (t : ℝ) :
    annProductInclusion S hn C T (annKernelCurve F S hn C T b z t) =
      actualBalancedKernelCurve F S.W S.slice_invariant b (annProductInclusion S hn C T z) t := rfl

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The actual smaller source inclusion is injective. -/
theorem annProductInclusion_injective : Function.Injective (annProductInclusion S hn C T) := by
  intro x y h
  exact Prod.ext (congrArg (fun q : G×Fiber ↦ q.1) h)
    (Subtype.ext (congrArg (fun q : G×Fiber ↦ q.2) h))

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- This actual smaller-source H curve starts at the literal representative. -/
theorem annKernelCurve_zero (b : K) (z : G×annProductOpen S hn C T) :
    annKernelCurve F S hn C T b z 0 = z := by
  apply annProductInclusion_injective S hn C T
  exact (annKernelCurve_inclusion F S hn C T b z 0).trans
    (actualBalancedKernelCurve_zero F S.W S.slice_invariant b (annProductInclusion S hn C T z))

/-- True native smoothness at time zero in the genuine smaller source. -/
theorem annKernelCurve_smoothAt (b : K) (z : G×annProductOpen S hn C T) :
    ContMDiffAt 𝓘(ℝ,ℝ) IP ∞ (annKernelCurve F S hn C T b z) 0 := by
  have hAmbient := actualBalancedKernelCurve_smoothAt F S.W S.slice_invariant b (annProductInclusion S hn C T z)
  have hProduct : ContMDiffAt 𝓘(ℝ,ℝ) IP ∞
      (actualBalancedKernelCurve F S.W S.slice_invariant b (annProductInclusion S hn C T z)) 0 := by
    simpa only [modelWithCornersSelf_prod] using hAmbient
  have hG : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (fun t ↦ (annKernelCurve F S hn C T b z t).1) 0 := hProduct.fst
  have hFiber : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Fiber) ∞
      (fun t ↦ (annKernelCurve F S hn C T b z t).2.val) 0 := hProduct.snd
  have hLift := (ContMDiffAt.subtypeVal_comp_iff (annProductOpen S hn C T)
    (fun t ↦ (annKernelCurve F S hn C T b z t).2) (0 : ℝ)).mp hFiber
  exact hG.prodMk hLift

/-- Exact native time derivative in the true open source is the same
actual balanced tuple already derived in the original ambient product. -/
theorem annKernelCurve_native_jet (b : K) (z : G×annProductOpen S hn C T) :
    (mfderiv 𝓘(ℝ,ℝ) IP (annKernelCurve F S hn C T b z) 0 : ℝ →L[ℝ] X) (1 : ℝ) =
      actualBalancedKernelTangent F S.W S.slice_invariant b (annProductInclusion S hn C T z) := by
  have hCurve := (annKernelCurve_smoothAt F S hn C T b z).mdifferentiableAt (by simp)
  have hInc := (openProductInclusion_smooth (D := D) (V := Fiber) (G := G) (annProductOpen S hn C T)).mdifferentiableAt (by simp)
    (x := annKernelCurve F S hn C T b z 0)
  have h := mfderiv_comp (0 : ℝ) hInc hCurve
  have hv := congrArg (fun A : ℝ →L[ℝ] X ↦ A (1 : ℝ)) h
  have hId := congrArg (fun A : X →L[ℝ] X ↦ A (mfderiv 𝓘(ℝ,ℝ) IP (annKernelCurve F S hn C T b z) 0 (1 : ℝ)))
    (openProductInclusion_jet (D := D) (V := Fiber) (G := G) (annProductOpen S hn C T) (annKernelCurve F S hn C T b z 0))
  have hFunc : annProductInclusion S hn C T ∘ annKernelCurve F S hn C T b z =
      actualBalancedKernelCurve F S.W S.slice_invariant b (annProductInclusion S hn C T z) :=
    funext (annKernelCurve_inclusion F S hn C T b z)
  have hF := congrArg (fun f : ℝ → G×Fiber ↦ (mfderiv 𝓘(ℝ,ℝ) IP f 0 : ℝ →L[ℝ] X) (1 : ℝ)) hFunc
  have hNative : (mfderiv 𝓘(ℝ,ℝ) IP
      (actualBalancedKernelCurve F S.W S.slice_invariant b (annProductInclusion S hn C T z)) 0 : ℝ →L[ℝ] X) (1 : ℝ) =
      actualBalancedKernelTangent F S.W S.slice_invariant b (annProductInclusion S hn C T z) := by
    have h0 := actualBalancedKernelCurve_native_jet F S.W S.slice_invariant b (annProductInclusion S hn C T z)
    change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,X)
      (actualBalancedKernelCurve F S.W S.slice_invariant b (annProductInclusion S hn C T z)) 0 : ℝ →L[ℝ] X) (1 : ℝ) =
        actualBalancedKernelTangent F S.W S.slice_invariant b (annProductInclusion S hn C T z) at h0
    convert! h0 using 1
  exact (hv.trans hId).symm.trans (hF.trans hNative)

/-- Every actual realized balanced K direction is genuinely killed by
the actual new quotient derivative; no vertical equality is assumed. -/
theorem annProjectionDifferential_balanced_zero (b : K) (z : G×annProductOpen S hn C T) :
    annProjectionDifferential S hn C T z
      (actualBalancedKernelTangent F S.W S.slice_invariant b (annProductInclusion S hn C T z)) = 0 := by
  letI := tubeChartedSpace T
  have hCurve := (annKernelCurve_smoothAt F S hn C T b z).mdifferentiableAt (by simp)
  have hProj := (annProductProjection_smooth S hn C T).mdifferentiableAt (by simp)
    (x := annKernelCurve F S hn C T b z 0)
  have h := mfderiv_comp (0 : ℝ) hProj hCurve
  have hv := congrArg (fun A : ℝ →L[ℝ] E ↦ A (1 : ℝ)) h
  have hEq : annProductProjection S hn C T ∘ annKernelCurve F S hn C T b z =
      (fun _ : ℝ ↦ annProductProjection S hn C T z) :=
    funext (fun t ↦ annBalancedMap_projection S hn C T (actualKernelStabilizerCurve F b t) z)
  have hZero := congrArg (fun f : ℝ → TubeQuotient T ↦
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f 0 : ℝ →L[ℝ] E) (1 : ℝ)) hEq
  have hConst : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun _ : ℝ ↦ annProductProjection S hn C T z) 0 : ℝ →L[ℝ] E) (1 : ℝ) = 0 := by rw [mfderiv_const];rfl
  have hRight := congrArg₂ (fun A : X →L[ℝ] E ↦ fun u : X ↦ A u)
    (congrArg (annProjectionDifferential S hn C T) (annKernelCurve_zero F S hn C T b z))
    (annKernelCurve_native_jet F S hn C T b z)
  exact hRight.symm.trans (hv.symm.trans (hZero.trans hConst))

end CannasHarness.Chapter28CanonicalAnnKernelCurves
