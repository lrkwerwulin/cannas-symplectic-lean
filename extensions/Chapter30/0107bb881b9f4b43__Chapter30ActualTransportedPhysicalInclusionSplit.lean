import CannasHarness.Chapter30ActualTransportedPhysicalLevelAtlas

/-! The induced physical inclusion is not only smooth in the
transported chart: the actual inverse-band coordinate supplies
a local smooth left inverse, hence a genuine native tangent split. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local instance bookActualInclusionSplitProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- On the actual transported level in the original ambient
manifold, the differential of the literal inclusion has a
continuous-linear left inverse at each actual physical point.
The native inverse first coordinate is on the original open band. -/
theorem book_actual_transported_level_inclusion_left_split
    (hμ : Continuous μ)
    (hForward : ContMDiff 𝓘(ℝ,F×Y) IE ∞ (bookActualPhysicalBandAmbient P))
    (hInverseFirst :
      let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun z : U => (P.physical.symm z).1))
    (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ∃ A : E →L[ℝ] F,
      A.comp (mfderiv IF IE (Subtype.val : Lt → M) y) = ContinuousLinearMap.id ℝ F := by
  classical
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let e := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let i : Lt → M := Subtype.val
  let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
  let j : Lt → U := bookActualBandLayerIncl t
  let s : U → L₀ := fun b => (P.physical.symm b).1
  let g : M → L₀ := fun z => if h : z∈U then s ⟨z,h⟩ else e.symm y
  have hG : (fun b : U => g b.val) = s := by
    funext b
    simp [g,b.property]
  have hgs : ContMDiffAt IE IF ∞ (fun b : U => g b.val) (j y) := by
    rw [hG]
    exact hInverseFirst (j y)
  have hg : ContMDiffAt IE IF ∞ g (i y) :=
    contMDiffAt_subtype_iff.mp hgs
  have hInv (z : Lt) : g (i z) = e.symm z := by
    have hz : i z∈U := (j z).property
    change (if h : i z∈U then s ⟨i z,h⟩ else e.symm y) = e.symm z
    rw [dif_pos hz]
    exact (book_actual_transported_level_inverse_value t P z).symm
  let ret : M → Lt := (e : L₀ → Lt) ∘ g
  have hRet : ContMDiffAt IE IF ∞ ret (i y) := (e.contMDiff (g (i y))).comp (i y) hg
  have hId : ret ∘ i = id := by
    funext z
    change e (g (i z)) = z
    rw [hInv,e.apply_symm_apply]
  have hI : ContMDiff IF IE ∞ i := book_actual_transported_level_inclusion_smooth t P hForward
  have hComp := mfderiv_comp (I:=IF) (I':=IE) (I'':=IF) y
    (hRet.mdifferentiableAt (by simp)) (hI.mdifferentiableAt (by simp))
  refine ⟨mfderiv IE IF ret (i y),hComp.symm.trans ?_⟩
  rw [hId,mfderiv_id]
  rfl

end Cannas.ActualBookNearbyFree
