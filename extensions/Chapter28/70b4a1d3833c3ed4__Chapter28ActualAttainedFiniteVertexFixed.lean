import CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
import CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section

open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAttainedFiniteVertexFixed
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet

variable {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [MulAction G M] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "Iℝ" => 𝓘(ℝ,ℝ)
local notation "V" => (D →L[ℝ] ℝ)

omit [MulAction G M] [PreconnectedSpace G] in
/-- Local chart implementation of zero-derivative constancy, used only
inside this proof of fixation and not counted as new chapter coverage. -/
private theorem vertex_orbit_locallyConstant (O : G → M) (hO : ContMDiff ID IE ∞ O)
    (hz : ∀ g, (show D →L[ℝ] E from mfderiv ID IE O g) = 0) : IsLocallyConstant O := by
  apply (IsLocallyConstant.iff_exists_open O).mpr
  intro g
  let c := chartAt D g
  let e := chartAt E (O g)
  let u := c g
  have hg : g ∈ c.source := mem_chart_source D g
  have hu : u ∈ c.target := c.map_source hg
  have he : O g ∈ e.source := mem_chart_source E (O g)
  have hc := mdifferentiable_chart (I:=ID) g
  have hd := mdifferentiable_chart (I:=IE) (O g)
  have hcg : c.symm u = g := c.left_inv hg
  have hcon : ContinuousAt (O ∘ c.symm) u :=
    hO.continuous.continuousAt.comp (hc.mdifferentiableAt_symm hu).continuousAt
  have hmem : e.source ∈ 𝓝 (O (c.symm u)) := by
    simpa only [hcg] using e.open_source.mem_nhds he
  have hW : c.target ∩ (O ∘ c.symm) ⁻¹' e.source ∈ 𝓝 u :=
    inter_mem (c.open_target.mem_nhds hu) (hcon hmem)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hW
  let B := Metric.ball u r
  let U := c.source ∩ c ⁻¹' B
  have ho : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hgu : g ∈ U := ⟨hg,Metric.mem_ball_self hr⟩
  let F : D → E := e ∘ O ∘ c.symm
  have hF (x : D) (hx : x ∈ B) : HasFDerivAt F (0 : D →L[ℝ] E) x := by
    have hW' := hsub hx
    let A : D →L[ℝ] E := mfderiv ID IE O (c.symm x)
    let B' : D →L[ℝ] D := mfderiv ID ID c.symm x
    let C : E →L[ℝ] E := mfderiv IE IE e (O (c.symm x))
    have hNative := (hd.mdifferentiableAt hW'.2).hasMFDerivAt.comp x
      ((hO.mdifferentiableAt (x:=c.symm x) (by simp)).hasMFDerivAt.comp x
        (hc.mdifferentiableAt_symm hW'.1).hasMFDerivAt)
    have hFrechet : HasFDerivAt F (C.comp (A.comp B')) x := hNative.hasFDerivAt
    apply hFrechet.congr_fderiv
    have hA : A = 0 := hz (c.symm x)
    rw [hA,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
  refine ⟨U,ho,hgu,?_⟩
  intro v hv
  have hfv : F (c v) = F u :=
    (convex_ball u r).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hF x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hF x hx).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hx)) hv.2 (Metric.mem_ball_self hr)
  have hvW := hsub hv.2
  have hvs : O v ∈ e.source := by
    have hs : O (c.symm (c v)) ∈ e.source := hvW.2
    simpa only [c.left_inv hv.1] using hs
  apply e.injOn hvs he
  change e (O (c.symm (c v))) = e (O (c.symm u)) at hfv
  simpa only [c.left_inv hv.1,hcg] using hfv

private theorem native_whole_group_fixes_of_zero_orbitJet (p : M)
    (hAct : ContMDiff (ModelWithCorners.prod ID IE) IE ∞ (fun gp : G×M ↦ gp.1 • gp.2))
    (hz : actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p = 0) :
    ∀ g : G, g • p = p := by
  let O : G → M := fun g ↦ g • p
  have hO : ContMDiff ID IE ∞ O := hAct.comp (contMDiff_id.prodMk contMDiff_const)
  have hZero (g : G) : (show D →L[ℝ] E from mfderiv ID IE O g) = 0 := by
    let A : M → M := fun x ↦ g • x
    let L : G → G := fun h ↦ g⁻¹ * h
    have hA : ContMDiff IE IE ∞ A := hAct.comp (contMDiff_const.prodMk contMDiff_id)
    have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
    have hLg : L g = 1 := inv_mul_cancel g
    have hEq : A ∘ (O ∘ L) = O := by
      funext h
      change g • ((g⁻¹*h) • p) = h • p
      rw [← mul_smul,mul_inv_cancel_left]
    have hChain := (hA.mdifferentiableAt (x:=O (L g)) (by simp)).hasMFDerivAt.comp g
      ((hO.mdifferentiableAt (x:=L g) (by simp)).hasMFDerivAt.comp g
        (hL.mdifferentiableAt (x:=g) (by simp)).hasMFDerivAt)
    let dA : E →L[ℝ] E := mfderiv IE IE A (O (L g))
    let dO : D →L[ℝ] E := mfderiv ID IE O (L g)
    let dL : D →L[ℝ] D := mfderiv ID ID L g
    have hFirst : dO = 0 := by
      change (show D →L[ℝ] E from mfderiv ID IE O (L g)) = 0
      rw [hLg]
      exact hz
    have hCmp : dA.comp (dO.comp dL) = 0 := by
      rw [hFirst,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
    have hC : HasMFDerivAt ID IE (A ∘ (O ∘ L)) g (dA.comp (dO.comp dL)) := hChain
    have hC0 : HasMFDerivAt ID IE (A ∘ (O ∘ L)) g (0 : D →L[ℝ] E) := hCmp ▸ hC
    have hO0 : HasMFDerivAt ID IE O g (0 : D →L[ℝ] E) := hEq ▸ hC0
    exact hO0.mfderiv
  have hLocal := vertex_orbit_locallyConstant O hO hZero
  intro g
  exact (hLocal.apply_eq_of_preconnectedSpace g (1 : G)).trans (one_smul G p)

/-- Every actual representative of every extreme value of the given
finite native moment hull is fixed by the whole original connected
group. The joint action and the Hamiltonian equation use the same
native differentiation. No local chart, fixed witness or marking is an
assumption of this implication. -/
theorem actualFiniteMomentVertex_representative_fixed [FiniteDimensional ℝ D]
    (μ : M → V) (p : M) (hμ : MDifferentiableAt IE 𝓘(ℝ,V) μ p)
    (hp : μ p ∈ originalRangeExtremePoints (range μ))
    (A : Set V) (hA : A.Finite) (hP : range μ = convexHull ℝ A)
    (hAct : ContMDiff (ModelWithCorners.prod ID IE) IE ∞ (fun gp : G×M ↦ gp.1 • gp.2))
    (ωp : E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ v : E, (∀ w : E, ωp v w = 0) → v = 0)
    (hHam : ∀ (X : D) (w : E), ωp (actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p X) w =
      (show E →L[ℝ] ℝ from mfderiv IE Iℝ (fun q ↦ μ q X) p) w) :
    (∀ g : G, g • p = p) ∧
      (show E →L[ℝ] V from mfderiv IE 𝓘(ℝ,V) μ p) = 0 := by
  obtain ⟨hJet,hOrbit⟩ := actualFiniteMomentVertex_zero_native_jets μ p hμ hp A hA hP ωp hNondeg hHam
  exact ⟨native_whole_group_fixes_of_zero_orbitJet p hAct hOrbit,hJet⟩

/-- Uses the previously verified actual compact extreme hull internally.
In this entry the same centered orbit charts already used for
finiteness provide the finite hull; no exterior finite V is required.
Genuine convexity is still an explicit input. -/
theorem actualOriginalMoment_all_attained_extreme_representatives_fixed
    [FiniteDimensional ℝ D] [CompactSpace M]
    (μ : M → V) (hInv : ∀ (g : G) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff IE 𝓘(ℝ,V) ∞ μ)
    (hConv : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod ID IE) IE ∞ (fun gp : G×M ↦ gp.1 • gp.2))
    (wForm : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ (p : M) (v : E), (∀ u : E, wForm p v u = 0) → v = 0)
    (hHam : ∀ (p : M) (X : D) (u : E), wForm p (actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p X) u =
      (show E →L[ℝ] ℝ from mfderiv IE Iℝ (fun q ↦ μ q X) p) u) :
    ∀ p : M, μ p ∈ originalRangeExtremePoints (range μ) →
      (∀ g : G, g • p = p) ∧
        (show E →L[ℝ] V from mfderiv IE 𝓘(ℝ,V) μ p) = 0 := by
  obtain ⟨hFinite,hHull⟩ := actualOriginalMoment_eq_finite_exact_vertex_hull
    μ hInv hμ.continuous hConv w
  intro p hp
  exact actualFiniteMomentVertex_representative_fixed μ p (hμ.mdifferentiableAt (by simp))
    hp _ hFinite hHull hAct (wForm p) (hNondeg p) (hHam p)

#print axioms actualFiniteMomentVertex_representative_fixed
#print axioms actualOriginalMoment_all_attained_extreme_representatives_fixed
end CannasHarness.Chapter28ActualAttainedFiniteVertexFixed
