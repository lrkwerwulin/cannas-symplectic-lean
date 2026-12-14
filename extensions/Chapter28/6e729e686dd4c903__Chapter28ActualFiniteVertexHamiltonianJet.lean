import CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections

private theorem clm_zero_on_nonempty_open {D F : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : D →L[ℝ] F) {U : Set D} (ho : IsOpen U) (hn : U.Nonempty)
    (hz : ∀ x ∈ U, L x = 0) : L = 0 := by
  obtain ⟨a,ha⟩ := hn
  ext x
  let l : ℝ → D := fun t ↦ a + t • x
  have hc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ l ⁻¹' U := by simpa [l] using ha
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hc).mem_nhds h0)
  have ht : r/2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    linarith
  have he := hz (l (r/2)) (hs ht)
  change L (a + (r/2) • x) = 0 at he
  rw [map_add,map_smul,hz a ha,zero_add] at he
  exact (smul_eq_zero.mp he).resolve_left (ne_of_gt (half_pos hr))

variable {D E G M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [MulAction G M] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "Iℝ" => 𝓘(ℝ,ℝ)
local notation "V" => (D →L[ℝ] ℝ)

private theorem native_fermat_at_global_min (f : M → ℝ) (p : M)
    (hf : ∀ q, f p ≤ f q) :
    (show E →L[ℝ] ℝ from mfderiv IE Iℝ f p) = 0 := by
  let c := extChartAt IE p
  let F : E → ℝ := f ∘ c.symm
  have hp : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
  have hm : IsMinOn F univ (c p) := by
    intro z _
    change f (c.symm (c p)) ≤ f (c.symm z)
    rw [hp]
    exact hf _
  have hfd : fderiv ℝ F (c p) = 0 := (hm.isLocalMin univ_mem).fderiv_eq_zero
  by_cases hd : MDifferentiableAt IE Iℝ f p
  · unfold mfderiv
    rw [if_pos hd,ModelWithCorners.range_eq_univ,fderivWithin_univ]
    simpa only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,Function.id_comp,c,F]
      using hfd
  · unfold mfderiv
    rw [if_neg hd]
    rfl

/-- The literally differentiated orbit map at the identity of the same
native action. No free part or stabilizer chart enters this jet. -/
def actualOriginalVertexOrbitJet (p : M) : D →L[ℝ] E :=
  mfderiv ID IE (fun g : G ↦ g • p) 1

/-- At the actual attained vertex, both the original moment derivative
and the infinitesimal orbit are zero. The Hamiltonian equation is
evaluated on the actual derivative of the original orbit map. The hull
hypothesis is on the genuine range itself. -/
theorem actualFiniteMomentVertex_zero_native_jets [FiniteDimensional ℝ D]
    (μ : M → V) (p : M) (hμ : MDifferentiableAt IE 𝓘(ℝ,V) μ p)
    (hp : μ p ∈ originalRangeExtremePoints (range μ))
    (A : Set V) (hA : A.Finite) (hP : range μ = convexHull ℝ A)
    (ωp : E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ v : E, (∀ w : E, ωp v w = 0) → v = 0)
    (hHam : ∀ (X : D) (w : E), ωp (actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p X) w =
      (show E →L[ℝ] ℝ from mfderiv IE Iℝ (fun q ↦ μ q X) p) w) :
    (show E →L[ℝ] V from mfderiv IE 𝓘(ℝ,V) μ p) = 0 ∧
      actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p = 0 := by
  let U := actualStrictVertexLieDirections (range μ) (μ p)
  obtain ⟨ho,hn⟩ := actualFiniteVertexStrictLieDirections_open_nonempty (range μ) (μ p) hp A hA hP
  have hcrit (X : D) (hX : X ∈ U) :
      (show E →L[ℝ] ℝ from mfderiv IE Iℝ (fun q ↦ μ q X) p) = 0 := by
    apply native_fermat_at_global_min
    intro q
    by_cases he : μ q = μ p
    · exact (congrArg (fun z : V ↦ z X) he).ge
    · exact (hX (μ q) (mem_range_self q) he).le
  let J : E →L[ℝ] V := mfderiv IE 𝓘(ℝ,V) μ p
  refine ⟨?_,clm_zero_on_nonempty_open (actualOriginalVertexOrbitJet (D:=D) (E:=E) (G:=G) p) ho hn ?_⟩
  · change J = 0
    apply ContinuousLinearMap.ext
    intro Y
    change (J Y : D →L[ℝ] ℝ) = 0
    apply clm_zero_on_nonempty_open (J Y) ho hn
    intro X hx
    let L : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have h := (L.hasFDerivAt (x:=μ p)).hasMFDerivAt.comp p hμ.hasMFDerivAt
    have he : L.comp J = 0 := h.mfderiv.symm.trans (hcrit X hx)
    exact congrArg (fun P : E →L[ℝ] ℝ ↦ P Y) he
  · intro X hx
    apply hNondeg
    intro Y
    rw [hHam,hcrit X hx]
    rfl

#print axioms actualOriginalVertexOrbitJet
#print axioms actualFiniteMomentVertex_zero_native_jets
end CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
