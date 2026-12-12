import CannasHarness.Chapter27ActualInvariantConstraintHaar
import CannasHarness.Chapter27ActualFixedHessianChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualRegularLeaf
open Ch27MorseFixed Ch27ActualRealMorse
open CannasHarness.Chapter28CompactFixedTangentAverage

section Native
variable {E V : Type} {Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Ordinary derivative of the actual coordinate inverse pullback
has the full original native rank, by differentiating its inverse. -/
theorem actual_native_inverse_chart_fderiv_surj
    (f : M → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ f)
    (e : OpenPartialHomeomorph M V) (p : M) (hp : p ∈ e.source) (he0 : e p = 0)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hD : Surjective (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f p)) :
    Surjective (fderiv ℝ (f ∘ e.symm) 0) := by
  have h0 : (0 : V) ∈ e.target := by simpa only [he0] using e.map_source hp
  have hback : e.symm (0 : V) = p := he0 ▸ e.left_inv hp
  have hM : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,V) :=
    ⟨he.mdifferentiableOn (by simp),hi.mdifferentiableOn (by simp)⟩
  let D : E →L[ℝ] Y := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f p
  let J : V →L[ℝ] E := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) e.symm 0
  have hJ : Surjective J := (hM.symm.mfderiv h0).surjective
  have hC : fderiv ℝ (f ∘ e.symm) 0 = D.comp J := by
    rw [← mfderiv_eq_fderiv]
    have h := mfderiv_comp (0 : V) (hf.mdifferentiableAt (by simp)) (hM.mdifferentiableAt_symm h0)
    have hDb : (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f (e.symm 0)) = D :=
      congrArg (fun q : M => (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f q)) hback
    exact h.trans (congrArg (fun A : E →L[ℝ] Y => A.comp J) hDb)
  rw [hC]
  exact hD.comp hJ

end Native

section Fixed
variable {D E G : Type} {Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- An actual original invariant smooth constraint of full native rank is
surjective already along the genuine fixed directions, in the ACTUAL
original coordinate inverse. No symplectic form on the constraint
fibre is required. -/
theorem actual_invariant_constraint_fderiv_surj_on_fixed_chart
    (ψ : SmoothAction D G E M) (μ : M → D →L[ℝ] ℝ) (X : D)
    (p : M) (hpFix : ∀ a : G, ψ.action a p=p)
    (e : OpenPartialHomeomorph M E) (hc : ActualFixedHessianChart ψ μ X p hpFix e)
    (f : M → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ f)
    (hInv : ∀ a q, f (ψ.action a q)=f q)
    (hSurj : Surjective (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f p)) :
    Surjective ((fderiv ℝ (f ∘ e.symm) 0).comp
      (fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)).subtypeL) := by
  let R := fixedTangentRepresentation ψ p hpFix
  let g : E → Y := f ∘ e.symm
  let A := fderiv ℝ g 0
  have h0 : (0 : E) ∈ e.target := by simpa only [hc.center] using e.map_source hc.mem_source
  have hg : ContDiffOn ℝ ∞ g e.target := (hf.comp_contMDiffOn hc.smooth_inverse).contDiffOn
  have hA : HasFDerivAt g A 0 :=
    ((hg 0 h0).contDiffAt (e.open_target.mem_nhds h0)).differentiableAt (by simp) |>.hasFDerivAt
  have hgInv (a : G) (u : E) (hu : u∈ e.target) : g (R a u)=g u := by
    have hq := e.map_target hu
    have hAct := (hc.source_invariant a (e.symm u)).mpr hq
    have hCoord := (hc.equivariant a (e.symm u) hq).trans (congrArg (R a) (e.right_inv hu))
    have hBack : e.symm (R a u)=ψ.action a (e.symm u) :=
      (congrArg e.symm hCoord).symm.trans (e.left_inv hAct)
    exact (congrArg f hBack).trans (hInv a (e.symm u))
  have hD := actual_invariant_fderiv_center R g A hA e.target e.open_target h0 hgInv
  apply actual_invariant_clm_surj_on_fixed_tangent R
    (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous A hD
  exact actual_native_inverse_chart_fderiv_surj f hf e p hc.mem_source hc.center
    hc.smooth_forward hc.smooth_inverse hSurj

end Fixed
#print axioms actual_native_inverse_chart_fderiv_surj
#print axioms actual_invariant_constraint_fderiv_surj_on_fixed_chart
end CannasHarness.Smooth.Ch27ActualRegularLeaf
