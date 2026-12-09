import CannasHarness.Ch22NativeKKSPatch
import CannasHarness.Ch22CompactCoadjointGeometry

/-! Cannas Homework 17(4),(5), printed 139/PDF147:b003, with a compact
finite-dimensional real Lie group. The actual coadjoint orbit
supports its actual smooth closed nondegenerate KKS form, realizing
the precise original signed generator pairing. Neither a coadjoint
atlas nor the KKS form is an input. The general noncompact immersed
case, smooth stabilizer Lie algebra identification, and Lie--Poisson
exercise are not asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22CompactCoadjointKKS
open Ch22NativeCoadjointAction Ch22NativeAdjointBracket Ch22KKSIntrinsicOrbitPairing
  Ch22KKSIntrinsicOrbitGenerator Ch22NativeKKSPatch Ch22CompactCoadjointGeometry
  Ch22KKSGlobalGluing Ch22KKSNativeLocal Ch23CompactOrbitLocalPatch Ch23CompactOrbitCoset

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

omit [CompactSpace G] in
/-- The actual continuous-dual action is on exactly the book's
finite-dimensional dual, through the canonical linear equivalence;
the comparison respects the actual inverse-conjugation action. -/
theorem coadjoint_continuousDual_matches_linearDual (g : G) (a : D →ₗ[ℝ] ℝ) :
    let E : (D →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (D →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    E (a.comp (adjointCLM (D := D) g⁻¹).toLinearMap) = coadjoint g (E a) := by
  ext X
  rfl

/-- Actual compact coadjoint KKS realization on one and the same
native induced-topology orbit manifold. A single genuine tangent
form recovers the original pairings through all group lifts,
nondegeneracy, smoothness on whole standard charts, and vanishing
real exterior derivative on those same charts. -/
theorem compact_coadjoint_native_kks (ξ : D →L[ℝ] ℝ) :
    letI : MulAction G (D →L[ℝ] ℝ) := coadjointAction
    let R := WrittenOrbitRange (D := D) (E := D →L[ℝ] ℝ) (G := G) ξ
    let O := MulAction.orbit G ξ
    let π : G → O := orbitEval (G := G) ξ
    ∃ A : ChartedSpace R O,
      letI : ChartedSpace R O := A
      IsManifold 𝓘(ℝ,R) ∞ O ∧
      ∃ om : NativeTwoForm (F := R) (M := O),
        (∀ (g : G) (X Y : D), om (π g)
          ![rightGenerator (D := D) (R := R) π g X,rightGenerator (D := D) (R := R) π g Y] =
          coadjoint g ξ (tangentBracket (G := G) X Y)) ∧
        (∀ (q : O) (u : TangentSpace 𝓘(ℝ,R) q), (∀ v, om q ![u,v] = 0) → u = 0) ∧
        (∀ b : O, ContDiffOn ℝ ∞ (inChart om b) (extChartAt 𝓘(ℝ,R) b).target) ∧
        (∀ b : O, EqOn (extDerivWithin (inChart om b) (extChartAt 𝓘(ℝ,R) b).target) 0
          (extChartAt 𝓘(ℝ,R) b).target) := by
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  letI : MulAction G (D →L[ℝ] ℝ) := coadjointAction
  let R := WrittenOrbitRange (D := D) (E := D →L[ℝ] ℝ) (G := G) ξ
  let O := MulAction.orbit G ξ
  let π : G → O := orbitEval (G := G) ξ
  let j : O → D →L[ℝ] ℝ := Subtype.val
  obtain ⟨A,hM,_hC,_hClosed,_hTop,hj,hJi,hp,hSub,hSec⟩ := compact_coadjoint_orbit_geometry (G := G) ξ
  letI : ChartedSpace R O := A
  letI : IsManifold 𝓘(ℝ,R) ∞ O := hM
  have hJ : Injective j := Subtype.val_injective
  have hVal (g : G) : j (π g) = coadjoint g ξ := rfl
  have hπO : Surjective π := by
    intro q
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp q.property
    exact ⟨g,Subtype.ext hg⟩
  obtain ⟨lift,hLift⟩ := hπO.hasRightInverse
  let gen := intrinsicGenerator (D := D) (R := R) π lift
  have hGenO : ∀ q : O, Surjective (gen q) := intrinsicGenerator_surjective π lift hp hSub
  have hLocal (b : O) (y : R) (hy : y ∈ (extChartAt 𝓘(ℝ,R) b).target) :
      ∃ V : Set R, IsOpen V ∧ y ∈ V ∧ V ⊆ (extChartAt 𝓘(ℝ,R) b).target ∧
        ∃ om : R → R [⋀^Fin 2]→L[ℝ] ℝ,
          KKSLocal V (genInChart gen b) (j ∘ (extChartAt 𝓘(ℝ,R) b).symm)
            (tangentBracket (G := G)) om := by
    let q := (chartAt R b).symm y
    let g := lift q
    have hq : π g = q := hLift q
    have htEq : (extChartAt 𝓘(ℝ,R) b).target = (chartAt R b).target := by
      rw [extChartAt_target]
      simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
    have hyt : y ∈ (chartAt R b).target := htEq ▸ hy
    obtain ⟨W,hW,hqW,s,hsg,hs,hsP⟩ := hSec g
    have hyw : (chartAt R b).symm y ∈ W := by
      change q ∈ W
      rw [← hq]
      exact hqW
    have hsy : s ((chartAt R b).symm y) ∈ (chartAt D g).source := by
      change s q ∈ (chartAt D g).source
      rw [← hq,hsg]
      exact mem_chart_source D g
    obtain ⟨V,hV,hyV,hVT,om,hK⟩ :=
      native_kks_patch_of_actual_section π j ξ hp hj hJ hJi hVal lift hLift s hW hs hsP g b y hyt hyw hsy
    exact ⟨V,hV,hyV,htEq.symm ▸ hVT,om,hK⟩
  obtain ⟨om,hPair,hND,hSmooth,hClosed⟩ := glue_native_kks gen hGenO j (tangentBracket (G := G)) hLocal
  refine ⟨A,hM,om,?_,hND,hSmooth,hClosed⟩
  intro g X Y
  have hh : gen (π g) = rightGenerator (D := D) (R := R) π g :=
    intrinsicGenerator_at_lift π j hJ ξ hVal lift hLift g
  have h := hPair (π g) X Y
  rw [hh,hVal] at h
  exact h

end CannasHarness.Smooth.Ch22CompactCoadjointKKS
