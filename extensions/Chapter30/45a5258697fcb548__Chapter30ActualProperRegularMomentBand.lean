import CannasHarness.Chapter30ActualSmoothNativeMomentProjection
import Mathlib.Topology.Maps.Proper.Basic

/-! The actual proper moment has an open set of genuine regular
values and true compact buffered bands. This is not a flow/trivialization
or a claim about isotropy or chamber polynomials. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Every point in the actual smooth product chart is a genuine
regular point, since the true differential of the literal
projection is surjective and factors through the native derivative. -/
theorem actual_native_regular_moment_points_isOpen
    (f : M→F) (hf : ContMDiff IE IF ∞ f) :
    IsOpen {p | Surjective (mfderiv IE IF f p)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨c,hpc,_hc0,_hc,hci,hClock⟩ :=
    actual_smooth_native_moment_projection f hf p hp
  let D : E→L[ℝ]F := mfderiv IE IF f p
  let K := LinearMap.ker D.toLinearMap
  let J : F×K→L[ℝ]F := ContinuousLinearMap.fst ℝ F K
  refine Filter.mem_of_superset (c.open_source.mem_nhds hpc) ?_
  intro q hq
  let y := c q
  have hy : y∈c.target := c.map_source hq
  have hq' : c.symm y=q := c.left_inv hq
  have hci' := (hci _ hy).contMDiffAt (c.open_target.mem_nhds hy)
  let g : F×K→F := f ∘ c.symm
  have hg : g=ᶠ[𝓝 y] (fun u => f p+J u) := by
    filter_upwards [c.open_target.mem_nhds hy] with u hu
    change f (c.symm u)=f p+(u.1)
    rw [hClock _ (c.map_target hu),c.right_inv hu]
  have hFD : HasFDerivAt (fun u => f p+J u) J y := J.hasFDerivAt.const_add (f p)
  let A : (F×K)→L[ℝ]E := mfderiv 𝓘(ℝ,F×K) IE c.symm y
  let B : E→L[ℝ]F := mfderiv IE IF f (c.symm y)
  have hG : (show F×K→L[ℝ]F from mfderiv 𝓘(ℝ,F×K) IF g y)=J :=
    hg.mfderiv_eq.trans hFD.hasMFDerivAt.mfderiv
  have hChain : B.comp A=J :=
    (mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hci'.mdifferentiableAt (by simp))).symm.trans hG
  have hB : Surjective B := fun v =>
    ⟨A (v,0),congrArg (fun L : F×K→L[ℝ]F => L (v,0)) hChain⟩
  let d : M→E→L[ℝ]F := fun z => mfderiv IE IF f z
  change Surjective (d q)
  exact hq' ▸ hB

omit [CompleteSpace E] [FiniteDimensional ℝ F] [IsManifold IE ∞ M] in
/-- Literal regular value of the original map; the empty fibre follows
the standard convention. -/
def actualNativeRegularMomentValueSet (f : M→F) : Set F :=
  {a | ∀ p : M, f p=a → Surjective (mfderiv IE IF f p)}

/-- The genuine critical-value set of a proper map is closed, by
proper closedness of the image of the actual closed critical source. -/
theorem actual_native_regular_moment_values_isOpen_of_proper
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (hProper : IsProperMap f) :
    IsOpen (actualNativeRegularMomentValueSet (E:=E) f) := by
  classical
  let C : Set M := {p | ¬Surjective (mfderiv IE IF f p)}
  have hC : IsClosed C := (actual_native_regular_moment_points_isOpen f hf).isClosed_compl
  have hImage : IsClosed (f '' C) := hProper.isClosedMap C hC
  have hEq : actualNativeRegularMomentValueSet (E:=E) f=(f '' C)ᶜ := by
    ext a
    change (∀ p : M, f p=a → Surjective (mfderiv IE IF f p)) ↔ a∉f '' C
    constructor
    · rintro h ⟨p,hp,hpa⟩
      exact hp (h p hpa)
    · intro h p hpa
      by_contra hp
      exact h ⟨p,hp,hpa⟩
  rw [hEq]
  exact hImage.isOpen_compl

/-- Actual compact buffered preimage around an actual regular value of
the proper map. There is no compactness or submersion assumption
away from the original fibre in the theorem statement. -/
theorem actual_native_proper_regular_moment_buffered_band
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (hProper : IsProperMap f) (a : F)
    (ha : a∈actualNativeRegularMomentValueSet (E:=E) f) :
    ∃ r : ℝ, 0<r ∧
      Metric.closedBall a (2*r)⊆actualNativeRegularMomentValueSet (E:=E) f ∧
      IsCompact (f ⁻¹' Metric.closedBall a (2*r)) ∧
      IsOpen (f ⁻¹' Metric.ball a r) ∧
      ∀ p∈f ⁻¹' Metric.closedBall a (2*r), Surjective (mfderiv IE IF f p) := by
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp
    ((actual_native_regular_moment_values_isOpen_of_proper f hf hProper).mem_nhds ha)
  let r := ε/3
  have hr : 0<r := div_pos hε (by norm_num)
  have hSmall : 2*r<ε := by dsimp only [r]; linarith
  have hB := (Metric.closedBall_subset_ball hSmall).trans hSub
  refine ⟨r,hr,hB,hProper.isCompact_preimage (isCompact_closedBall _ _),
    Metric.isOpen_ball.preimage hf.continuous,fun p hp => ?_⟩
  exact (hB hp) p rfl

#print axioms actual_native_regular_moment_points_isOpen
#print axioms actual_native_regular_moment_values_isOpen_of_proper
#print axioms actual_native_proper_regular_moment_buffered_band
end CannasHarness.Smooth.Ch30BookCircle
