import CannasHarness.Chapter28CanonicalAssociatedSymplecticModel

/-! Literal full ann(K)-product pullback of the genuine descended model,
using its actual quotient map and the SAME canonical linear normal
transport. This is not the unrelated nonlinear original omega pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalAnnSymplecticPullback
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28ActualClosedBasicReduction
open CannasHarness.Chapter28CanonicalAnnKernelCurves
open CannasHarness.Chapter28BasicDescentRegularity
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber
local notation "Y" => D×N
local notation "IX" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local instance smallCharts : ChartedSpace X (G×annProductOpen S hn C T) :=
  inferInstanceAs (ChartedSpace (ModelProd D Fiber) (G×annProductOpen S hn C T))
local instance oldSourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T
variable (F : ActualOrbitLocalFactorization ψ p)
  (omega : M → LinearMap.BilinForm ℝ E) (hBp : omega p = B) (ha : B.IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
  (R : UniformOrbitProduct T)

omit [IsMulCommutative G] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- True inverse-source ambient point cancellation. -/
theorem annAmbientInverse_source (z : G×annProductOpen S hn C T) :
    annAmbientInverse S hn C T (annProductSourceHomeomorph S hn C T z) = annProductInclusion S hn C T z :=
  congrArg (annProductInclusion S hn C T) ((annProductSourceHomeomorph S hn C T).symm_apply_apply z)

omit [IsMulCommutative G] in
/-- Literal cancellation of both full native tangent transports, not
just equality of tensor restrictions on the zero section. -/
theorem canonicalTransportedCoupling_source_pullback (z : G×annProductOpen S hn C T) :
    Form.pullback (E := X) (F := Y) (annProductSourceHomeomorph S hn C T)
      (canonicalOldCouplingTwoForm S hn C T F) z =
        actualProductCouplingTwoForm S.W F B (annProductInclusion S hn C T z) := by
  let e := annProductSourceHomeomorph S hn C T
  let J := annProductTangent S hn
  have hJet : (mfderiv IX IY e z : X →L[ℝ] Y) = J.toContinuousLinearMap := by
    have h := annProductSource_native_jet S hn C T z
    convert! h using 1
  have hPoint := annAmbientInverse_source S hn C T z
  have hForm := canonicalOldCouplingTwoForm_formula S hn C T F (e z)
  apply ContinuousAlternatingMap.ext
  intro vs
  have hEval := congrArg (fun A : Y [⋀^Fin 2]→L[ℝ] ℝ ↦ A
    ((mfderiv IX IY e z : X →L[ℝ] Y) ∘ vs)) hForm
  have hCancel : J.symm.toContinuousLinearMap ∘ ((mfderiv IX IY e z : X →L[ℝ] Y) ∘ vs) = vs := by
    funext i
    have hi := congrArg (fun A : X →L[ℝ] Y ↦ A (vs i)) hJet
    exact (congrArg J.symm hi).trans (J.symm_apply_apply (vs i))
  change (canonicalOldCouplingTwoForm S hn C T F (e z))
      ((mfderiv IX IY e z : X →L[ℝ] Y) ∘ vs) =
    (actualProductCouplingTwoForm S.W F B (annAmbientInverse S hn C T (e z)))
      (J.symm.toContinuousLinearMap ∘ ((mfderiv IX IY e z : X →L[ℝ] Y) ∘ vs)) at hEval
  exact hEval.trans ((congrArg
    (actualProductCouplingTwoForm S.W F B (annAmbientInverse S hn C T (e z))) hCancel).trans
      (congrArg (fun q : G×Fiber ↦ actualProductCouplingTwoForm S.W F B q vs) hPoint))

include omega hBp ha homega R in
/-- Exact FULL native pullback along the actual ann-product projection
of the genuine constructed canonical symplectic model. -/
theorem canonicalAssociatedSymplecticForm_ann_pullback :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    Form.pullback (E := X) (F := E) (annProductProjection S hn C T)
      (canonicalAssociatedSymplecticForm S hn C T F omega hBp ha homega R).form =
        fun z ↦ actualProductCouplingTwoForm S.W F B (annProductInclusion S hn C T z) := by
  letI := tubeChartedSpace T
  letI := tube_isManifold T
  have hE : ContMDiff IX IY ∞ (annProductSourceHomeomorph S hn C T) := by
    have h := annProductSource_smooth S hn C T
    convert! h using 1 <;> exact modelWithCornersSelf_prod
  have hP : ContMDiff IY 𝓘(ℝ,E) ∞ (tubeProjection T) := by
    have h := tubeProjection_smooth T
    convert! h using 1
    exact modelWithCornersSelf_prod
  have hPull := canonicalAssociatedSymplecticForm_pullback S hn C T F omega hBp ha homega R
  funext z
  have hComp := tensor_pullback_comp_at (E := X) (F := Y) (V := E)
    (annProductSourceHomeomorph S hn C T) (tubeProjection T)
    (canonicalAssociatedSymplecticForm S hn C T F omega hBp ha homega R).form z
    (hE.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  rw [hPull] at hComp
  exact hComp.symm.trans (canonicalTransportedCoupling_source_pullback S hn C T F z)

include omega hBp ha homega R in
/-- Literal native pullback on the true ann-product source determines
this constructed canonical form UNIQUELY on the actual quotient. -/
theorem canonicalAssociatedSymplecticForm_ann_unique
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hBeta : letI := tubeChartedSpace T
      Form.pullback (E := X) (F := E) (annProductProjection S hn C T) beta =
        fun z ↦ actualProductCouplingTwoForm S.W F B (annProductInclusion S hn C T z)) :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    beta = (canonicalAssociatedSymplecticForm S hn C T F omega hBp ha homega R).form := by
  letI := tubeChartedSpace T
  letI := tube_isManifold T
  funext q
  obtain ⟨z,rfl⟩ := annProductProjection_surjective S hn C T q
  have h1 := congrFun hBeta z
  have h2 := congrFun (canonicalAssociatedSymplecticForm_ann_pullback S hn C T F omega hBp ha homega R) z
  have hEq := h1.trans h2.symm
  apply tensorTwo_precomp_injective (V := X) (W := E) (annProjectionDifferential S hn C T z)
    (annProductProjection_native_surjective S hn C T R z)
  exact hEq

end CannasHarness.Chapter28CanonicalAnnSymplecticPullback
