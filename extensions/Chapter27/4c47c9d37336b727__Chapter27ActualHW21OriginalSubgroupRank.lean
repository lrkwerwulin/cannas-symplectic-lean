import CannasHarness.Chapter27ActualHW21ArbitrarySubgroupFixedChart
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Actual locally constant ranks for an arbitrary original subgroup

Differentiate equivariance of the true Bochner window at every nearby
original fixed point, before choosing a component model. This ties
rank to the native derivative rather than to an abstract slice.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21OriginalFixed
open Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K

abbrev HW21OriginalFix (ψ : SmoothAction D T E M) (G : Subgroup T) :=
  hw21SubgroupFix ψ G

abbrev HW21FixedSpace (ψ : SmoothAction D T E M) (G : Subgroup T) (p : M) :=
  hw21SubgroupFixedTangent ψ G p

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem hw21DerivativeConjugacy (ψ : SmoothAction D T E M) (H : Subgroup T)
    (p : M) (hp : p ∈ hw21SubgroupFix ψ H)
    (C : PartialDiffeomorph IM IM M E ∞)
    (hC : ∀ z ∈ C.source, ∀ g : H,
      C (ψ.action g z) = hw21SubgroupDerivativeHom ψ H p hp g (C z))
    (q : M) (hq : q ∈ C.source) (hf : q ∈ hw21SubgroupFix ψ H)
    (g : H) (v : E) :
    (show E →L[ℝ] E from mfderiv IM IM C q) (mfderiv IM IM (ψ.action g) q v) =
      mfderiv IM IM (ψ.action g) p (mfderiv IM IM C q v) := by
  let B : E →L[ℝ] E := mfderiv IM IM C q
  let A : E →L[ℝ] E := hw21SubgroupDerivativeHom ψ H p hp g
  have hqC : MDifferentiableAt IM IM C q := C.mdifferentiableAt (by simp) hq
  have hact : ContMDiff IM IM ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hCact : MDifferentiableAt IM IM C (ψ.action g q) := by
    simpa only [hf g] using hqC
  have hleft := mfderiv_comp q hCact (hact.mdifferentiableAt (by simp))
  have hdp : (show E →L[ℝ] E from mfderiv IM IM C (ψ.action g q)) = B := by rw [hf g]
  have hleft' : (show E →L[ℝ] E from mfderiv IM IM (C ∘ ψ.action g) q) =
      B.comp (show E →L[ℝ] E from mfderiv IM IM (ψ.action g) q) :=
    hleft.trans (congrArg (fun F : E →L[ℝ] E =>
      F.comp (show E →L[ℝ] E from mfderiv IM IM (ψ.action g) q)) hdp)
  have hAD := A.hasFDerivAt (x := C q)
  have hright := mfderiv_comp q hAD.hasMFDerivAt.mdifferentiableAt hqC
  have hright' : (show E →L[ℝ] E from mfderiv IM IM (A ∘ C) q) = A.comp B :=
    hright.trans (congrArg (fun F : E →L[ℝ] E => F.comp B) hAD.hasMFDerivAt.mfderiv)
  have hloc : (C ∘ ψ.action g) =ᶠ[𝓝 q] (A ∘ C) := by
    filter_upwards [C.open_source.mem_nhds hq] with z hz
    exact hC z hz g
  exact congrArg (fun F : E →L[ℝ] E => F v) (hleft'.symm.trans
    ((hloc.mfderiv_eq (I := IM) (I' := IM)).trans hright'))

/-- The actual ambient chart derivative restricts to an equivalence
of the original subgroup's derivative-fixed spaces at nearby points. -/
theorem hw21NearbyOriginalFixedSpaces [CompleteSpace E] [T2Space M]
    (ψ : SmoothAction D T E M) (G : Subgroup T) (p : HW21OriginalFix ψ G) :
    ∃ C : PartialDiffeomorph IM IM M E ∞, p.val ∈ C.source ∧
      ∀ (q : HW21OriginalFix ψ G), q.val ∈ C.source →
        ∃ F : HW21FixedSpace ψ G q.val ≃L[ℝ] HW21FixedSpace ψ G p.val,
          ∀ v, (F v).val = mfderiv IM IM C q.val v.val := by
  let H := G.topologicalClosure
  have hpH : p.val ∈ hw21SubgroupFix ψ H :=
    (hw21SubgroupFix_closure ψ G).symm ▸ p.property
  obtain ⟨C,hp,_,_,hC⟩ := hw21ActualCompactSubgroupBochnerChart ψ H
    G.isClosed_topologicalClosure.isCompact p.val hpH
  refine ⟨C,hp,?_⟩
  intro q hq
  have hqH : q.val ∈ hw21SubgroupFix ψ H :=
    (hw21SubgroupFix_closure ψ G).symm ▸ q.property
  have hLoc : IsLocalDiffeomorphAt IM IM ∞ C q.val := ⟨C,hq,Set.eqOn_refl _ _⟩
  let L : E ≃L[ℝ] E := hLoc.mfderivToContinuousLinearEquiv (by simp)
  have hconj (g : G) (v : E) :
      L (mfderiv IM IM (ψ.action g) q.val v) =
        mfderiv IM IM (ψ.action g) p.val (L v) :=
    hw21DerivativeConjugacy ψ H p.val hpH C (fun z hz a => (hC z hz a).2)
      q.val hq hqH ⟨g.val,G.le_topologicalClosure g.property⟩ v
  let F : HW21FixedSpace ψ G q.val ≃L[ℝ] HW21FixedSpace ψ G p.val :=
    { toFun := fun v => ⟨L v,fun g => (hconj g v).symm.trans (congrArg L (v.property g))⟩
      invFun := fun v => ⟨L.symm v,fun g => by
        apply L.injective
        rw [hconj,L.apply_symm_apply,v.property g]⟩
      left_inv := fun v => Subtype.ext (L.symm_apply_apply v)
      right_inv := fun v => Subtype.ext (L.apply_symm_apply v)
      map_add' := fun u v => Subtype.ext (L.map_add u v)
      map_smul' := fun a v => Subtype.ext (L.map_smul a v)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨F,fun _ => rfl⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
def hw21FixedRank (ψ : SmoothAction D T E M) (G : Subgroup T) (p : HW21OriginalFix ψ G) : ℕ :=
  Module.finrank ℝ (HW21FixedSpace ψ G p.val)

theorem hw21FixedRank_locallyConstant [CompleteSpace E] [T2Space M]
    (ψ : SmoothAction D T E M) (G : Subgroup T) :
    IsLocallyConstant (hw21FixedRank ψ G) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨C,hp,hC⟩ := hw21NearbyOriginalFixedSpaces ψ G p
  refine ⟨Subtype.val ⁻¹' C.source,C.open_source.preimage continuous_subtype_val,hp,?_⟩
  intro q hq
  obtain ⟨F,_⟩ := hC q hq
  exact F.toLinearEquiv.finrank_eq

theorem hw21FixedRank_on_component [CompleteSpace E] [T2Space M]
    (ψ : SmoothAction D T E M) (G : Subgroup T) (p q : HW21OriginalFix ψ G)
    (hq : q ∈ connectedComponent p) : hw21FixedRank ψ G q = hw21FixedRank ψ G p :=
  (hw21FixedRank_locallyConstant ψ G).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hq mem_connectedComponent

#print axioms hw21NearbyOriginalFixedSpaces
#print axioms hw21FixedRank_locallyConstant
#print axioms hw21FixedRank_on_component
end CannasHarness.Smooth.Ch27HW21OriginalFixed
