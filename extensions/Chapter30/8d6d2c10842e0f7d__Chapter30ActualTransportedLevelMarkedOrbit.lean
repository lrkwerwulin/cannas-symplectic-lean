import CannasHarness.Chapter30ActualTransportedPhysicalLevelAtlas

/-! Native maps into the actual transported level are recovered
from their ambient maps by the true inverse-band first coordinate.
In particular the actual orbit chart through a physical point
has its genuine transported-level derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

/-- The literal original ambient orbit derivative at the group
identity, with its specified real Lie tangent marking. -/
def bookActualMarkedAmbientOrbitJet
    {ι G E V M : Type*} [Fintype ι] [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [ChartedSpace V G] [TopologicalSpace M] [ChartedSpace E M]
    [MulAction G M] (m : BookActualClockCoordinates ι ≃L[ℝ] V) (x : M) :
    BookActualClockCoordinates ι →L[ℝ] E := by
  let f : G → M := fun g => g • x
  let A : V →L[ℝ] E := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f (1:G)
  exact A.comp m.toContinuousLinearMap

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
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualTransportedMarkedOrbitProdChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- There is a true ambient smooth retraction germ onto the
literal fixed level in its transported atlas. It agrees with
the identity everywhere on that same fixed level. -/
theorem book_actual_transported_level_local_retraction
    (hμ : Continuous μ)
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1)) (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ∃ S : M → Lt, ContMDiffAt IE IF ∞ S y.val ∧ S ∘ (Subtype.val : Lt → M) = id := by
  classical
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let d := bookActualTransportedLevelDiffeomorph (F:=F) t P
  let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
  let j : Lt → U := bookActualBandLayerIncl t
  let f : U → L₀ := fun z => (P.physical.symm z).1
  let g : M → L₀ := fun z => if h : z∈U then f ⟨z,h⟩ else d.symm y
  have hE : (fun b : U => g b.val) = f := funext fun z => dif_pos z.property
  have hgs : ContMDiffAt IE IF ∞ (fun b : U => g b.val) (j y) := by
    rw [hE]
    exact hB (j y)
  have hg : ContMDiffAt IE IF ∞ g y.val := contMDiffAt_subtype_iff.mp hgs
  refine ⟨(d : L₀ → Lt) ∘ g,d.contMDiff.contMDiffAt.comp y.val hg,?_⟩
  funext z
  have hJ : g z.val = f (j z) := dif_pos (j z).property
  change d (g z.val) = z
  have hV : f (j z) = d.symm z := (book_actual_transported_level_inverse_value t P z).symm
  rw [hJ,hV,d.apply_symm_apply]

/-- A map with values in this actual fixed level is native smooth
at a point if its original ambient representative is, with no
smoothness of the level map assumed. -/
theorem book_actual_transported_level_smooth_factor_at
    {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace X] [ChartedSpace A X]
    (hμ : Continuous μ)
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (f : X → Lt) (x : X)
    (h : ContMDiffAt 𝓘(ℝ,A) IE ∞ ((Subtype.val : Lt → M) ∘ f) x) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ContMDiffAt 𝓘(ℝ,A) IF ∞ f x := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  obtain ⟨S,hS,hLeft⟩ := book_actual_transported_level_local_retraction t P hμ hB (f x)
  have hC : S ∘ ((Subtype.val : Lt → M) ∘ f) = f := by
    funext z
    exact congrFun hLeft (f z)
  rw [← hC]
  exact hS.comp x h

section MarkedOrbit
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G]
local notation "IV" => 𝓘(ℝ,V)

/-- The marked orbit derivative on this literal fixed level, in
its original transported native chart. -/
def bookActualTransportedMarkedOrbitJet
    (m : BookActualClockCoordinates ι ≃L[ℝ] V) (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    Y →L[ℝ] F := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let f : G → Lt := fun g => g • y
  let A : V →L[ℝ] F := mfderiv IV IF f (1:G)
  exact A.comp m.toContinuousLinearMap

theorem book_actual_transported_orbit_smooth_at_one
    (hμ : Continuous μ)
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (y : Lt) (hOrbit : ContMDiffAt IV IE ∞ (fun g : G => g • y.val) (1:G)) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ContMDiffAt IV IF ∞ (fun g : G => g • y) (1:G) :=
  book_actual_transported_level_smooth_factor_at t P hμ hB _ _ hOrbit

/-- The jet of the *actual* level orbit maps to the ambient
marked orbit jet along the literal ambient inclusion. -/
theorem book_actual_transported_marked_orbit_inclusion_jet
    (m : BookActualClockCoordinates ι ≃L[ℝ] V)
    (hμ : Continuous μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (y : Lt) (hOrbit : ContMDiffAt IV IE ∞ (fun g : G => g • y.val) (1:G)) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    (mfderiv IF IE (Subtype.val : Lt → M) y : F →L[ℝ] E).comp
        (bookActualTransportedMarkedOrbitJet (F:=F) t P m y) =
      bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let i : Lt → M := Subtype.val
  let o : G → Lt := fun g => g • y
  have ho : ContMDiffAt IV IF ∞ o (1:G) := book_actual_transported_orbit_smooth_at_one t P hμ hB y hOrbit
  have hi : ContMDiff IF IE ∞ i := book_actual_transported_level_inclusion_smooth t P hF
  have hjet := mfderiv_comp (I:=IV) (I':=IF) (I'':=IE) (f:=o) (g:=i) (1:G)
    (hi.mdifferentiableAt (by simp)) (ho.mdifferentiableAt (by simp))
  have hy : o 1 = y := one_smul G y
  rw [hy] at hjet
  apply ContinuousLinearMap.ext
  intro a
  exact (DFunLike.congr_fun hjet (m a)).symm

end MarkedOrbit
end Cannas.ActualBookNearbyFree
