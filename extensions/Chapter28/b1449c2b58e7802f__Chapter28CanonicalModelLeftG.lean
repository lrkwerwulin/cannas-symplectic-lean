import CannasHarness.Chapter28ActualCouplingLeftG
import CannasHarness.Chapter28RawWholeZeroOrbitComparison

/-! True full original-G invariance of the constructed descended model,
via actual ann projection and its unique native full-tensor descent.
Source balanced-H basicness is not substituted for this claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalModelLeftG
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28BasicDescentRegularity
open CannasHarness.Chapter28OpenProductInclusion
open CannasHarness.Chapter28NativeOpenProductLeftMap
open CannasHarness.Chapter28ActualCouplingLeftG
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Chapter28CanonicalAnnSymplecticPullback
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (omega : M → LinearMap.BilinForm ℝ E) (S : ActualCanonicalOrbitFiber ψ p (omega p)) (hn : (omega p).Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "Fiber" => (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local notation "IE" => 𝓘(ℝ,E)
local instance ambientCharts : ChartedSpace X (G×Fiber) := nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance smallCharts : ChartedSpace X (G×annProductOpen S hn C T) :=
  inferInstanceAs (ChartedSpace (ModelProd D Fiber) (G×annProductOpen S hn C T))
local instance quotientCharts : ChartedSpace E (TubeQuotient T) := tubeChartedSpace T
local instance quotientManifold : IsManifold IE ∞ (TubeQuotient T) := tube_isManifold T

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  [IsManifold IE ∞ M] [T2Space M] in
/-- The actual ann projection intertwines the literal original LEFT-G
maps, preserving the SAME canonical normal. -/
theorem annProjection_left_G (a : G) (z : G×annProductOpen S hn C T) :
    quotientAction T a (annProductProjection S hn C T z) =
      annProductProjection S hn C T (nativeOpenProductLeftMap (S := Fiber) (annProductOpen S hn C T) a z) :=
  quotientAction_representative T a z.1 ((annProductSourceHomeomorph S hn C T z).2)

variable (F : ActualOrbitLocalFactorization ψ p) (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
  (R : UniformOrbitProduct T)
include ha homega R in
/-- The genuine native descended canonical symplectic form is preserved
by EVERY actual original G element, not only the stabilizer. -/
theorem canonicalAssociatedSymplecticForm_left_G (a : G) :
    Form.pullback (E := E) (F := E) (quotientAction T a)
      (canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R).form =
        (canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R).form := by
  let Q := canonicalAssociatedSymplecticForm S hn C T F omega rfl ha homega R
  let pi := annProductProjection S hn C T
  let Lg := nativeOpenProductLeftMap (S := Fiber) (annProductOpen S hn C T) a
  have hQ : ContMDiff IE IE ∞ (quotientAction T a) :=
    (quotientAction_smooth T).comp (contMDiff_const.prodMk contMDiff_id)
  have hPi : ContMDiff IX IE ∞ pi := by
    have h := annProductProjection_smooth S hn C T
    convert! h using 1
    exact modelWithCornersSelf_prod
  have hL := nativeOpenProductLeftMap_smooth (D := D) (S := Fiber) (G := G) (annProductOpen S hn C T) a
  have hPull := canonicalAssociatedSymplecticForm_ann_pullback S hn C T F omega rfl ha homega R
  have hInv := nativeOpenProductLeftMap_restricted_invariance (D := D) (S := Fiber) (G := G)
    (annProductOpen S hn C T) a (actualProductCouplingTwoForm S.W F (omega p))
    (actualProductCouplingTwoForm_left_G F S.W S.slice_invariant (omega p) a)
  have hConj : quotientAction T a ∘ pi = pi ∘ Lg := funext (annProjection_left_G omega S hn C T a)
  apply canonicalAssociatedSymplecticForm_ann_unique S hn C T F omega rfl ha homega R
    (Form.pullback (E := E) (F := E) (quotientAction T a) Q.form)
  funext z
  have h1 := tensor_pullback_comp_at (E := X) (F := E) (V := E) pi (quotientAction T a) Q.form z
    (hPi.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp))
  have h2 := tensor_pullback_comp_at (E := X) (F := X) (V := E) Lg pi Q.form z
    (hL.mdifferentiableAt (by simp)) (hPi.mdifferentiableAt (by simp))
  rw [hPull] at h2
  exact h1.trans ((congrArg (fun f : G×annProductOpen S hn C T → TubeQuotient T ↦
    Form.pullback (E := X) (F := E) f Q.form z) hConj).trans (h2.symm.trans (congrFun hInv z)))

end CannasHarness.Chapter28CanonicalModelLeftG
